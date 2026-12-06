// Rubik's Cube solver for make.fun's rubiks-cube-solver-01-run-20261206.
//
// Herbert Kociemba's two-phase algorithm, written from the algorithm's
// published description: a cubie model, Kociemba coordinates with pruning
// tables built at run time by breadth-first search, and an iterative
// deepening search that keeps the shortest solution it finds inside a
// fixed, node-counted budget. Nothing here is copied from another solver;
// the move definitions are the standard quarter-turn tables for the
// U,R,F,D,L,B facelet order the competition kit defines.
//
// Half-turn metric: each of U, U2, U' counts one move. The search is
// deterministic: budgets are counted in search nodes, never in wall time,
// so two runs write identical bytes.
//
// What makes this entry stronger than a plain two-phase search:
// every cube is solved three ways and the shortest verified answer wins -
//   1. the cube as given,
//   2. its inverse (a solution of the inverse, reversed and inverted,
//      solves the cube and is often shorter), and
//   3. the cube viewed from another axis (a quarter-turn of the whole
//      cube about the left-right axis, which makes the front-back axis
//      the solver's up-down axis), mapped back through the rotation.
// A trial whose mapped-back moves do not re-solve the cube is discarded.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ basics

const FACES = 'URFDLB';
const moveName = (m: number): string =>
  FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// Factorials and binomial coefficients for the coordinate encodings.
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800];
function binom(n: number, k: number): number {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) s = (s * (n - i)) / (i + 1);
  return s;
}

// Factorial number system: a permutation of 0..n-1 <-> an integer.
function permToIndex(seq: readonly number[]): number {
  let code = 0;
  const n = seq.length;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (seq[j] < seq[i]) smaller++;
    code = code * (n - i) + smaller;
  }
  return code;
}
function indexToPerm(code: number, n: number): number[] {
  const items: number[] = [];
  for (let i = 0; i < n; i++) items.push(i);
  const seq = new Array<number>(n);
  let c = code;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const idx = (c / f) | 0;
    c -= idx * f;
    seq[i] = items.splice(idx, 1)[0];
  }
  return seq;
}

// Combinadic: strictly increasing positions p[0] < ... < p[k-1] <->
// sum over i of C(p[i], i+1). The reversed form below ranks the solved
// slice (edges in the last four slots) as 0, which the pruning tables
// need, since their breadth-first search starts at index 0.
function combToIndex(pos: readonly number[]): number {
  let s = 0;
  for (let i = 0; i < pos.length; i++) s += binom(pos[i], i + 1);
  return s;
}
function indexToComb(a: number, k: number): number[] {
  const pos = new Array<number>(k);
  for (let i = k - 1; i >= 0; i--) {
    let p = i;
    while (binom(p + 1, i + 1) <= a) p++;
    pos[i] = p;
    a -= binom(p, i + 1);
  }
  return pos;
}
function revCombToIndex(pos: readonly number[]): number {
  return combToIndex(pos.map((p) => 11 - p).reverse());
}
function indexToRevComb(a: number, k: number): number[] {
  return indexToComb(a, k).map((x) => 11 - x).reverse();
}

// ------------------------------------------------------------------ cubies
//
// Corners URF=0 UFL=1 ULB=2 UBR=3 DFR=4 DLF=5 DBL=6 DRB=7.
// Edges   UR=0 UF=1 UL=2 UB=3 DR=4 DF=5 DL=6 DB=7 FR=8 FL=9 BL=10 BR=11.
// A state is four arrays: which cubie sits in each position, and each
// cubie's orientation. The quarter-turn tables below are the standard
// definitions: table[f] lists, for each position, the position the cubie
// now sitting there came from, and how its orientation changes.

interface CubeState {
  cp: number[];
  co: number[];
  ep: number[];
  eo: number[];
}

function solvedState(): CubeState {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
function cloneState(s: CubeState): CubeState {
  return { cp: s.cp.slice(), co: s.co.slice(), ep: s.ep.slice(), eo: s.eo.slice() };
}
function statesEqual(a: CubeState, b: CubeState): boolean {
  for (let i = 0; i < 8; i++) if (a.cp[i] !== b.cp[i] || a.co[i] !== b.co[i]) return false;
  for (let i = 0; i < 12; i++) if (a.ep[i] !== b.ep[i] || a.eo[i] !== b.eo[i]) return false;
  return true;
}
function isSolvedState(s: CubeState): boolean {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
}

// Quarter-turn tables, faces U,R,F,D,L,B in order.
const TURN_CP: readonly (readonly number[])[] = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const TURN_CO: readonly (readonly number[])[] = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const TURN_EP: readonly (readonly number[])[] = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const TURN_EO: readonly (readonly number[])[] = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// One clockwise quarter turn of face f (0..5), in place.
function quarterTurn(s: CubeState, f: number): void {
  const cp = TURN_CP[f], co = TURN_CO[f], ep = TURN_EP[f], eo = TURN_EO[f];
  const ncp = new Array<number>(8), nco = new Array<number>(8);
  const nep = new Array<number>(12), neo = new Array<number>(12);
  for (let i = 0; i < 8; i++) {
    ncp[i] = s.cp[cp[i]];
    nco[i] = (s.co[cp[i]] + co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    nep[i] = s.ep[ep[i]];
    neo[i] = (s.eo[ep[i]] + eo[i]) % 2;
  }
  s.cp = ncp; s.co = nco; s.ep = nep; s.eo = neo;
}

// Move m = face * 3 + power (0 quarter, 1 half, 2 counter-quarter).
function applyMove(s: CubeState, m: number): void {
  const f = (m / 3) | 0;
  const n = (m % 3) + 1;
  for (let k = 0; k < n; k++) quarterTurn(s, f);
}
function applyMoves(s: CubeState, moves: readonly number[]): void {
  for (const m of moves) applyMove(s, m);
}

// The inverse of a move: same face, quarter <-> counter-quarter, half stays.
function invertMove(m: number): number {
  const p = m % 3;
  return (m / 3 | 0) * 3 + (p === 0 ? 2 : p === 2 ? 0 : 1);
}

// The inverse cube: undoing a state. A cubie at position i holding piece
// p with orientation o sits, in the inverse, at position p holding piece
// i with the negated orientation.
function inverseState(s: CubeState): CubeState {
  const out = solvedState();
  for (let i = 0; i < 8; i++) {
    out.cp[s.cp[i]] = i;
    out.co[s.cp[i]] = (3 - s.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    out.ep[s.ep[i]] = i;
    out.eo[s.ep[i]] = s.eo[i];
  }
  return out;
}

// Composition of two states: (a after b) as position -> piece maps, with
// orientations added along the way. Used to shift the rotation trial's
// target back to the solved state.
function composeStates(a: CubeState, b: CubeState): CubeState {
  const out = solvedState();
  for (let i = 0; i < 8; i++) {
    out.cp[i] = a.cp[b.cp[i]];
    out.co[i] = (a.co[b.cp[i]] + b.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    out.ep[i] = a.ep[b.ep[i]];
    out.eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2;
  }
  return out;
}

// ------------------------------------------------------------------ facelets
//
// Facelet indices of each corner (3) and edge (2), from the kit's net:
// faces U,R,F,D,L,B in blocks of 9, read row by row from outside.
// The colour names of the pieces in home position.

const CORNER_FACELETS: readonly (readonly number[])[] = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELETS: readonly (readonly number[])[] = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOURS = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOURS = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Parse a 54-letter facelet string into a cubie state. Returns null when
// the string is not a reachable cube. Centres are checked: each face's
// centre must carry its own letter.
function parseFacelets(text: string): CubeState | null {
  if (typeof text !== 'string' || !/^[URFDLB]{54}$/.test(text)) return null;
  for (let i = 0; i < 6; i++) if (text[9 * i + 4] !== FACES[i]) return null;
  return parseFaceletsLoose(text);
}

// The same parse without the centre check: used for a whole-cube rotation,
// whose centres are permuted by the rotation.
function parseFaceletsLoose(text: string): CubeState | null {
  const s = solvedState();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (
      ori < 3 &&
      text[CORNER_FACELETS[i][ori]] !== 'U' &&
      text[CORNER_FACELETS[i][ori]] !== 'D'
    ) ori++;
    if (ori === 3) return null;
    const a = text[CORNER_FACELETS[i][ori]];
    const b = text[CORNER_FACELETS[i][(ori + 1) % 3]];
    const c = text[CORNER_FACELETS[i][(ori + 2) % 3]];
    const j = CORNER_COLOURS.findIndex((cc) => cc[0] === a && cc[1] === b && cc[2] === c);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    s.cp[i] = j;
    s.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = text[EDGE_FACELETS[i][0]];
    const b = text[EDGE_FACELETS[i][1]];
    let j = EDGE_COLOURS.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOURS.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    s.ep[i] = j;
    s.eo[i] = o;
  }
  return s;
}

// Render a cubie state back to a facelet string (standard centres).
function stateToFacelets(s: CubeState): string {
  const out = new Array<string>(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++)
    for (let n = 0; n < 3; n++)
      out[CORNER_FACELETS[i][(n + s.co[i]) % 3]] = CORNER_COLOURS[s.cp[i]][n];
  for (let i = 0; i < 12; i++)
    for (let n = 0; n < 2; n++)
      out[EDGE_FACELETS[i][(n + s.eo[i]) % 2]] = EDGE_COLOURS[s.ep[i]][n];
  return out.join('');
}

// ------------------------------------------------------------------ coordinates
//
// twist: corner orientation, base 3 over co[0..6] (0..2186).
// flip:  edge orientation, base 2 over eo[0..10] (0..2047).
// slice: reversed-combinadic index of the four slice edges FR,FL,BL,BR
//        (pieces 8..11) among the twelve edge slots (0..494).
// span:  slice * 24 + the order of the slice edges (0..11879).
// home:  corners 0..5 (URF..DLF): combination of their slots among the
//        eight corner slots * 720 + the order of those corners (0..20159).
// upper: edges 0..2 (UR,UF,UL): combination * 6 + order (0..1319).
// lower: edges 3..5 (UB,DR,DF): combination * 6 + order (0..1319).
//        At a phase-1 leaf these two merge into:
// across: edges 0..5: combination * 720 + order (0..20159), valid only
//        when those edges sit in the eight non-slice slots.
// turn:  the order of the slice edges inside the slice slots (0..23).
// parity: parity of the corner permutation (0..1).

function twistIndex(s: CubeState): number {
  let v = 0;
  for (let i = 0; i < 7; i++) v = v * 3 + s.co[i];
  return v;
}
function setTwist(s: CubeState, v: number): void {
  let sum = 0;
  for (let i = 6; i >= 0; i--) {
    s.co[i] = v % 3;
    sum += s.co[i];
    v = (v / 3) | 0;
  }
  s.co[7] = (3 - (sum % 3)) % 3;
}
function flipIndex(s: CubeState): number {
  let v = 0;
  for (let i = 0; i < 11; i++) v = v * 2 + s.eo[i];
  return v;
}
function setFlip(s: CubeState, v: number): void {
  let sum = 0;
  for (let i = 10; i >= 0; i--) {
    s.eo[i] = v % 2;
    sum += s.eo[i];
    v = (v / 2) | 0;
  }
  s.eo[11] = (2 - (sum % 2)) % 2;
}
function sliceSlots(s: CubeState): number[] {
  const pos: number[] = [];
  for (let i = 0; i < 12; i++) if (s.ep[i] >= 8) pos.push(i);
  return pos;
}
function sliceIndex(s: CubeState): number {
  return revCombToIndex(sliceSlots(s));
}
function setSlice(s: CubeState, a: number): void {
  const pos = indexToRevComb(a, 4);
  const inSlice = new Set(pos);
  let hi = 8, lo = 0;
  for (let i = 0; i < 12; i++) s.ep[i] = inSlice.has(i) ? hi++ : lo++;
}
function spanIndex(s: CubeState): number {
  const pos = sliceSlots(s);
  const order = pos.map((p) => s.ep[p] - 8);
  return revCombToIndex(pos) * 24 + permToIndex(order);
}
function setSpan(s: CubeState, v: number): void {
  const a = (v / 24) | 0, b = v % 24;
  const pos = indexToRevComb(a, 4);
  const order = indexToPerm(b, 4);
  const inSlice = new Set(pos);
  let lo = 0;
  for (let i = 0; i < 12; i++) {
    if (inSlice.has(i)) s.ep[i] = 8 + order[pos.indexOf(i)];
    else s.ep[i] = lo++;
  }
}
function homeIndex(s: CubeState): number {
  const pos: number[] = [], order: number[] = [];
  for (let i = 0; i < 8; i++)
    if (s.cp[i] <= 5) { pos.push(i); order.push(s.cp[i]); }
  return combToIndex(pos) * 720 + permToIndex(order);
}
function setHome(s: CubeState, v: number): void {
  const a = (v / 720) | 0, b = v % 720;
  const pos = indexToComb(a, 6);
  const order = indexToPerm(b, 6);
  const inSet = new Set(pos);
  let o = 6;
  for (let i = 0; i < 8; i++) {
    if (inSet.has(i)) s.cp[i] = order[pos.indexOf(i)];
    else s.cp[i] = o++;
  }
}
function edgeTrioIndex(s: CubeState, lo: number, hi: number): number {
  const pos: number[] = [], order: number[] = [];
  for (let i = 0; i < 12; i++)
    if (s.ep[i] >= lo && s.ep[i] <= hi) { pos.push(i); order.push(s.ep[i] - lo); }
  return combToIndex(pos) * 6 + permToIndex(order);
}
function setEdgeTrio(s: CubeState, v: number, lo: number): void {
  const a = (v / 6) | 0, b = v % 6;
  const pos = indexToComb(a, 3);
  const order = indexToPerm(b, 3);
  const inSet = new Set(pos);
  let o = 0;
  for (let i = 0; i < 12; i++) {
    if (inSet.has(i)) s.ep[i] = lo + order[pos.indexOf(i)];
    else { while (o >= lo && o <= lo + 2) o++; s.ep[i] = o++; }
  }
}
function acrossIndex(s: CubeState): number {
  const pos: number[] = [], order: number[] = [];
  for (let i = 0; i < 12; i++)
    if (s.ep[i] <= 5) { pos.push(i); order.push(s.ep[i]); }
  return combToIndex(pos) * 720 + permToIndex(order);
}
function turnIndex(s: CubeState): number {
  const order: number[] = [];
  for (let i = 8; i < 12; i++) order.push(s.ep[i] - 8);
  return permToIndex(order);
}
function parityIndex(s: CubeState): number {
  let swaps = 0;
  for (let i = 7; i >= 1; i--)
    for (let j = i - 1; j >= 0; j--) if (s.cp[j] > s.cp[i]) swaps++;
  return swaps % 2;
}

// ------------------------------------------------------------------ tables

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_SPAN = 11880;
const N_HOME = 20160, N_ACROSS = 20160, N_TRIO = 1320, N_TURN = 24;

// Phase 2 moves only: U, U2, U', R2, F2, D, D2, D', L2, B2.
const MOVES_PHASE2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];

interface Tables {
  twistMove: Int32Array;
  flipMove: Int32Array;
  sliceMove: Int32Array;
  spanMove: Int32Array;
  homeMove: Int32Array;
  upperMove: Int32Array;
  lowerMove: Int32Array;
  acrossMove2: Int32Array; // N_ACROSS x 10, phase-2 moves only
  turnMove2: Int32Array; // N_TURN x 10
  parityMove2: Int8Array; // 2 x 10
  mergePos: Int16Array; // 220 x 220 -> combined combination, or -1
  mergeMask: Uint8Array; // 220 x 220 -> 6-bit interleave mask
  mergeOrder: Int16Array; // 64 x 36 -> combined order
  pruneTwistSlice: Int8Array; // N_TWIST x N_SLICE
  pruneFlipSlice: Int8Array; // N_FLIP x N_SLICE
  pruneHome: Int8Array; // N_HOME x N_TURN x 2
  pruneAcross: Int8Array; // N_ACROSS x N_TURN x 2
}

// A move table for one coordinate: table[i * 18 + m] is the coordinate
// after move m. Built by putting a fresh cube into coordinate i, turning
// it, and reading the coordinate back.
function buildMoveTable(
  size: number,
  setFn: (s: CubeState, v: number) => void,
  getFn: (s: CubeState) => number,
): Int32Array {
  const table = new Int32Array(size * 18);
  const c = solvedState();
  for (let i = 0; i < size; i++) {
    c.cp = [0, 1, 2, 3, 4, 5, 6, 7];
    c.co = [0, 0, 0, 0, 0, 0, 0, 0];
    c.ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    setFn(c, i);
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) {
        quarterTurn(c, f);
        table[i * 18 + f * 3 + p] = getFn(c);
      }
      quarterTurn(c, f); // the fourth turn restores the set state
    }
  }
  return table;
}

// A pruning table: breadth-first distances from index 0 over the given
// moves, where next(i, move) is the index after that move.
function buildPruning(
  size: number,
  moves: readonly number[],
  nextFn: (i: number, m: number) => number,
): Int8Array {
  const table = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  table[0] = 0;
  queue[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const i = queue[head++];
    const d = table[i] + 1;
    for (let k = 0; k < moves.length; k++) {
      const j = nextFn(i, moves[k]);
      if (table[j] === -1) {
        table[j] = d;
        queue[tail++] = j;
      }
    }
  }
  return table;
}

let TABLES: Tables | null = null;

function buildTables(): Tables {
  if (TABLES) return TABLES;
  const t = {} as Tables;
  t.twistMove = buildMoveTable(N_TWIST, setTwist, twistIndex);
  t.flipMove = buildMoveTable(N_FLIP, setFlip, flipIndex);
  t.sliceMove = buildMoveTable(N_SLICE, setSlice, sliceIndex);
  t.spanMove = buildMoveTable(N_SPAN, setSpan, spanIndex);
  t.homeMove = buildMoveTable(N_HOME, setHome, homeIndex);
  t.upperMove = buildMoveTable(N_TRIO, (c, v) => setEdgeTrio(c, v, 0), (c) => edgeTrioIndex(c, 0, 2));
  t.lowerMove = buildMoveTable(N_TRIO, (c, v) => setEdgeTrio(c, v, 3), (c) => edgeTrioIndex(c, 3, 5));

  // Phase-2-only move tables, indexed by position in MOVES_PHASE2.
  const across2 = new Int32Array(N_ACROSS * 10);
  const turn2 = new Int32Array(N_TURN * 10);
  const parity2 = new Int8Array(2 * 10);
  {
    const c = solvedState();
    for (let i = 0; i < N_ACROSS; i++) {
      const a = (i / 720) | 0, b = i % 720;
      const pos = indexToComb(a, 6);
      const order = indexToPerm(b, 6);
      c.cp = [0, 1, 2, 3, 4, 5, 6, 7];
      c.co = [0, 0, 0, 0, 0, 0, 0, 0];
      c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
      const inSet = new Set(pos);
      let o = 6;
      for (let sIdx = 0; sIdx < 12; sIdx++) {
        if (inSet.has(sIdx)) c.ep[sIdx] = order[pos.indexOf(sIdx)];
        else if (sIdx < 8) c.ep[sIdx] = o++;
        else c.ep[sIdx] = sIdx; // slice slots hold slice pieces 8..11
      }
      for (let k = 0; k < 10; k++) {
        const d = cloneState(c);
        applyMove(d, MOVES_PHASE2[k]);
        across2[i * 10 + k] = acrossIndex(d);
      }
    }
    for (let i = 0; i < N_TURN; i++) {
      const order = indexToPerm(i, 4);
      c.cp = [0, 1, 2, 3, 4, 5, 6, 7];
      c.co = [0, 0, 0, 0, 0, 0, 0, 0];
      c.ep = [0, 1, 2, 3, 4, 5, 6, 7, 0, 0, 0, 0];
      c.eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
      for (let sIdx = 0; sIdx < 4; sIdx++) c.ep[8 + sIdx] = 8 + order[sIdx];
      for (let k = 0; k < 10; k++) {
        const d = cloneState(c);
        applyMove(d, MOVES_PHASE2[k]);
        turn2[i * 10 + k] = turnIndex(d);
      }
    }
    for (let p = 0; p < 2; p++)
      for (let k = 0; k < 10; k++)
        parity2[p * 10 + k] = p ^ (MOVES_PHASE2[k] % 3 === 1 ? 0 : 1);
  }
  t.acrossMove2 = across2;
  t.turnMove2 = turn2;
  t.parityMove2 = parity2;

  // Merge tables: the across coordinate from the upper and lower trios.
  // mergePos maps the two combination parts to the combined combination;
  // mergeMask maps them to the 6-bit interleave mask; mergeOrder maps
  // (mask, order-upper, order-lower) to the combined order.
  const mergePos = new Int16Array(220 * 220);
  const mergeMask = new Uint8Array(220 * 220);
  for (let a1 = 0; a1 < 220; a1++) {
    for (let a2 = 0; a2 < 220; a2++) {
      const p = indexToComb(a1, 3), q = indexToComb(a2, 3);
      const set = new Set(p);
      let overlap = false;
      for (const x of q) if (set.has(x)) { overlap = true; break; }
      if (overlap) {
        mergePos[a1 * 220 + a2] = -1;
        mergeMask[a1 * 220 + a2] = 0;
        continue;
      }
      const merged: number[] = [];
      let i = 0, j = 0, mask = 0;
      while (i < 3 || j < 3) {
        if (j === 3 || (i < 3 && p[i] < q[j])) {
          merged.push(p[i++]);
          mask |= 1 << (merged.length - 1);
        } else merged.push(q[j++]);
      }
      mergePos[a1 * 220 + a2] = combToIndex(merged);
      mergeMask[a1 * 220 + a2] = mask;
    }
  }
  const mergeOrder = new Int16Array(64 * 36);
  for (let mask = 0; mask < 64; mask++) {
    let bits = 0;
    for (let b = 0; b < 6; b++) if (mask & (1 << b)) bits++;
    if (bits !== 3) continue;
    for (let b1 = 0; b1 < 6; b1++) {
      for (let b2 = 0; b2 < 6; b2++) {
        const o1 = indexToPerm(b1, 3), o2 = indexToPerm(b2, 3);
        const seq = new Array<number>(6);
        let i1 = 0, i2 = 0;
        for (let sIdx = 0; sIdx < 6; sIdx++) {
          if (mask & (1 << sIdx)) seq[sIdx] = o1[i1++];
          else seq[sIdx] = 3 + o2[i2++];
        }
        mergeOrder[mask * 36 + b1 * 6 + b2] = permToIndex(seq);
      }
    }
  }
  t.mergePos = mergePos;
  t.mergeMask = mergeMask;
  t.mergeOrder = mergeOrder;

  // Pruning tables.
  const allMoves = Array.from({ length: 18 }, (_, m) => m);
  t.pruneTwistSlice = buildPruning(N_TWIST * N_SLICE, allMoves, (i, m) => {
    const tw = (i / N_SLICE) | 0, sl = i % N_SLICE;
    return t.twistMove[tw * 18 + m] * N_SLICE + t.sliceMove[sl * 18 + m];
  });
  t.pruneFlipSlice = buildPruning(N_FLIP * N_SLICE, allMoves, (i, m) => {
    const fl = (i / N_SLICE) | 0, sl = i % N_SLICE;
    return t.flipMove[fl * 18 + m] * N_SLICE + t.sliceMove[sl * 18 + m];
  });
  const p2idx = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
  t.pruneHome = buildPruning(N_HOME * N_TURN * 2, p2idx, (i, k) => {
    const par = i % 2, sp = ((i / 2) | 0) % N_TURN, hm = (i / 2 / N_TURN) | 0;
    const m = MOVES_PHASE2[k];
    return (
      t.homeMove[hm * 18 + m] * N_TURN + t.turnMove2[sp * 10 + k]
    ) * 2 + t.parityMove2[par * 10 + k];
  });
  t.pruneAcross = buildPruning(N_ACROSS * N_TURN * 2, p2idx, (i, k) => {
    const par = i % 2, sp = ((i / 2) | 0) % N_TURN, ac = (i / 2 / N_TURN) | 0;
    const m = MOVES_PHASE2[k];
    return (
      t.acrossMove2[ac * 10 + k] * N_TURN + t.turnMove2[sp * 10 + k]
    ) * 2 + t.parityMove2[par * 10 + k];
  });
  TABLES = t;
  return t;
}

// ------------------------------------------------------------------ search
//
// Phase 1 drives the cube into the subgroup H = <U,D,R2,F2,L2,B2>
// (oriented corners and edges, slice edges in the slice). Phase 2 solves
// inside H. The search is iterative deepening over phase 1; at each
// phase-1 leaf, phase 2 runs from its pruning-table lower bound upward.
// The shortest solution found inside the node budget wins. A quarter turn
// never follows a move of the same face, and of a pair of opposite faces
// only the first in the order U D, R L, F B may be followed by the other,
// which keeps each reachable state on one canonical path.

function facesAfter(last: number): number[] {
  const out: number[] = [];
  for (let f = 0; f < 6; f++) {
    if (f === last) continue;
    if (last < 6 && last >= 3 && f === last - 3) continue;
    for (let p = 0; p < 3; p++) out.push(f * 3 + p);
  }
  return out;
}
function phase2After(last: number): number[] {
  const out: number[] = [];
  for (let k = 0; k < 10; k++) {
    const f = (MOVES_PHASE2[k] / 3) | 0;
    if (f === last) continue;
    if (last < 6 && last >= 3 && f === last - 3) continue;
    out.push(k);
  }
  return out;
}
const NEXT_PHASE1 = Array.from({ length: 7 }, (_, last) => facesAfter(last));
const NEXT_PHASE2 = Array.from({ length: 7 }, (_, last) => phase2After(last));

// Solve one cube state to the solved state. Returns the move list, or
// null when the budget runs out before any solution is found.
function solveState(cube: CubeState, nodeBudget: number, maxLength = 22): number[] | null {
  const t = buildTables();
  const twist0 = twistIndex(cube);
  const flip0 = flipIndex(cube);
  const slice0 = sliceIndex(cube);
  const span0 = spanIndex(cube);
  const home0 = homeIndex(cube);
  const upper0 = edgeTrioIndex(cube, 0, 2);
  const lower0 = edgeTrioIndex(cube, 3, 5);
  const par0 = parityIndex(cube);
  const path = new Int8Array(64);
  let best: number[] | null = null;
  let bestLen = maxLength + 1;
  let spent = 0;
  let stopped = false;

  const distPhase1 = (tw: number, fl: number, sl: number): number =>
    Math.max(t.pruneTwistSlice[tw * N_SLICE + sl], t.pruneFlipSlice[fl * N_SLICE + sl]);
  const distPhase2 = (ac: number, hm: number, sp: number, par: number): number =>
    Math.max(
      t.pruneAcross[(ac * N_TURN + sp) * 2 + par],
      t.pruneHome[(hm * N_TURN + sp) * 2 + par],
    );

  function phase2(depth: number, togo: number, ac: number, hm: number, sp: number, par: number, last: number): boolean {
    if (++spent > nodeBudget) { stopped = true; return false; }
    if (togo === 0) return distPhase2(ac, hm, sp, par) === 0;
    if (distPhase2(ac, hm, sp, par) > togo) return false;
    const next = NEXT_PHASE2[last];
    for (let n = 0; n < next.length; n++) {
      const k = next[n];
      const m = MOVES_PHASE2[k];
      path[depth] = m;
      if (
        phase2(
          depth + 1,
          togo - 1,
          t.acrossMove2[ac * 10 + k],
          t.homeMove[hm * 18 + m],
          t.turnMove2[sp * 10 + k],
          t.parityMove2[par * 10 + k],
          (m / 3) | 0,
        )
      ) return true;
      if (stopped) return false;
    }
    return false;
  }

  function startPhase2(d1: number): void {
    let hm = home0, spn = span0, par = par0, up = upper0, lo = lower0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      hm = t.homeMove[hm * 18 + m];
      spn = t.spanMove[spn * 18 + m];
      par ^= m % 3 === 1 ? 0 : 1;
      up = t.upperMove[up * 18 + m];
      lo = t.lowerMove[lo * 18 + m];
    }
    const sp = spn % 24;
    const a1 = (up / 6) | 0, b1 = up % 6, a2 = (lo / 6) | 0, b2 = lo % 6;
    const mk = a1 * 220 + a2;
    if (t.mergePos[mk] < 0) return;
    const ac =
      t.mergePos[mk] * 720 + t.mergeOrder[t.mergeMask[mk] * 36 + b1 * 6 + b2];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = distPhase2(ac, hm, sp, par);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, ac, hm, sp, par, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stopped) return;
    }
  }

  function phase1(depth: number, togo: number, tw: number, fl: number, sl: number, last: number): void {
    if (++spent > nodeBudget) { stopped = true; return; }
    if (togo === 0) {
      // In the subgroup when oriented and sliced; skip when the last
      // move already belongs to phase 2, so the split point is unique.
      if (distPhase1(tw, fl, sl) === 0 && (depth === 0 || !MOVES_PHASE2.includes(path[depth - 1])))
        startPhase2(depth);
      return;
    }
    if (distPhase1(tw, fl, sl) > togo) return;
    const next = NEXT_PHASE1[last];
    for (let n = 0; n < next.length; n++) {
      const m = next[n];
      path[depth] = m;
      phase1(
        depth + 1,
        togo - 1,
        t.twistMove[tw * 18 + m],
        t.flipMove[fl * 18 + m],
        t.sliceMove[sl * 18 + m],
        (m / 3) | 0,
      );
      if (stopped) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stopped; d1++)
    phase1(0, d1, twist0, flip0, slice0, 6);
  return best;
}

// ------------------------------------------------------------------ rotation
//
// A whole-cube quarter turn about the left-right axis: the up face becomes
// the front face, front becomes down, down becomes back, back becomes up,
// left and right stay put. As a 3x3 rotation matrix it sends a point
// (x, y, z) to (x, -z, y). The rotation is applied to a facelet string by
// moving each sticker to the facelet with the rotated position and the
// rotated outward normal; positions come from the cubie geometry, so the
// within-face layout is handled exactly. The face map it induces is
// U->F, R->R, F->D, D->B, L->L, B->U.

const CORNER_POS: readonly (readonly number[])[] = [
  [1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1],
  [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1],
];
const EDGE_POS: readonly (readonly number[])[] = [
  [1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1],
  [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1],
  [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1],
];
const FACE_NORMAL: readonly (readonly number[])[] = [
  [0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1],
];
// Rotation about the left-right axis, (x, y, z) -> (x, -z, y).
const ROT_X: readonly (readonly number[])[] = [
  [1, 0, 0],
  [0, 0, -1],
  [0, 1, 0],
];

function rotatePoint(p: readonly number[], r: readonly (readonly number[])[]): number[] {
  return [
    r[0][0] * p[0] + r[0][1] * p[1] + r[0][2] * p[2],
    r[1][0] * p[0] + r[1][1] * p[1] + r[1][2] * p[2],
    r[2][0] * p[0] + r[2][1] * p[1] + r[2][2] * p[2],
  ];
}

// The facelet index with a given cubie position and outward normal.
function faceletAt(pos: readonly number[], normal: readonly number[]): number {
  const key = (p: readonly number[], n: readonly number[]): string =>
    p.join(',') + '|' + n.join(',');
  // Built once, on first use, from the corner and edge geometry.
  if (faceletAtCache === null) {
    const map = new Map<string, number>();
    for (let i = 0; i < 8; i++)
      for (let n = 0; n < 3; n++)
        map.set(
          key(CORNER_POS[i], FACE_NORMAL[(CORNER_FACELETS[i][n] / 9) | 0]),
          CORNER_FACELETS[i][n],
        );
    for (let i = 0; i < 12; i++)
      for (let n = 0; n < 2; n++)
        map.set(
          key(EDGE_POS[i], FACE_NORMAL[(EDGE_FACELETS[i][n] / 9) | 0]),
          EDGE_FACELETS[i][n],
        );
    for (let f = 0; f < 6; f++) map.set(key(FACE_NORMAL[f], FACE_NORMAL[f]), 9 * f + 4);
    faceletAtCache = map;
  }
  const found = faceletAtCache.get(key(pos, normal));
  if (found === undefined) throw new Error('no facelet at that position');
  return found;
}
let faceletAtCache: Map<string, number> | null = null;

function rotateFacelets(text: string): string {
  const out = new Array<string>(54);
  const put = (positions: readonly (readonly number[])[], facelets: readonly (readonly number[])[]): void => {
    for (let i = 0; i < positions.length; i++) {
      for (let n = 0; n < facelets[i].length; n++) {
        const idx = facelets[i][n];
        const normal = FACE_NORMAL[(idx / 9) | 0];
        out[faceletAt(rotatePoint(positions[i], ROT_X), rotatePoint(normal, ROT_X))] = text[idx];
      }
    }
  };
  put(CORNER_POS, CORNER_FACELETS);
  put(EDGE_POS, EDGE_FACELETS);
  for (let f = 0; f < 6; f++)
    out[faceletAt(rotatePoint(FACE_NORMAL[f], ROT_X), rotatePoint(FACE_NORMAL[f], ROT_X))] =
      text[9 * f + 4];
  return out.join('');
}

// The face permutation the rotation induces: faceMap[old face] = new face.
function rotationFaceMap(): number[] {
  const fm = new Array<number>(6);
  for (let f = 0; f < 6; f++) {
    const n2 = rotatePoint(FACE_NORMAL[f], ROT_X);
    fm[f] = FACE_NORMAL.findIndex(
      (n) => n[0] === n2[0] && n[1] === n2[1] && n[2] === n2[2],
    );
  }
  return fm;
}

// ------------------------------------------------------------------ trials

const NODES_FORWARD = 20_000_000;
const NODES_PER_TRIAL = 10_000_000;

// Solve one cube by three trials and keep the shortest solution whose
// moves re-solve the cube. Returns null only when no trial finds one.
function solveCube(cube: CubeState): number[] | null {
  const facelets = stateToFacelets(cube);
  let best: number[] | null = null;
  const consider = (moves: number[] | null): void => {
    if (!moves) return;
    const check = cloneState(cube);
    applyMoves(check, moves);
    if (!isSolvedState(check)) return;
    if (!best || moves.length < best.length) best = moves;
  };

  // Trial 1: the cube as given. It gets the largest budget: on the
  // practice set the 19-move answer for one cube only appears past
  // 15M nodes, while the other trials plateau by 10M.
  consider(solveState(cloneState(cube), NODES_FORWARD));

  // Trial 2: the inverse cube. A solution of the inverse, reversed with
  // every move inverted, solves the cube.
  {
    const inv = inverseState(cube);
    const solved = solveState(inv, NODES_PER_TRIAL);
    if (solved) consider(solved.slice().reverse().map(invertMove));
  }

  // Trial 3: the cube rotated about the left-right axis, so the solver's
  // up-down axis is the cube's front-back axis. The rotated cube is
  // solved towards the rotated solved state, not the standard one: the
  // search runs on X = T^-1 o R(C), where T is the rotated solved state,
  // and a solution of X takes R(C) to T. Moves map back through the
  // inverse face permutation.
  {
    const fm = rotationFaceMap();
    const invFm = new Array<number>(6);
    for (let f = 0; f < 6; f++) invFm[fm[f]] = f;
    const rotated = parseFaceletsLoose(rotateFacelets(facelets));
    const target = parseFaceletsLoose(rotateFacelets(stateToFacelets(solvedState())));
    if (rotated && target) {
      const shifted = composeStates(inverseState(target), rotated);
      const solved = solveState(shifted, NODES_PER_TRIAL);
      if (solved) {
        // Guard: the moves must take the rotated cube to its target.
        const check = cloneState(rotated);
        applyMoves(check, solved);
        if (statesEqual(check, target))
          consider(solved.map((m) => invFm[(m / 3) | 0] * 3 + (m % 3)));
      }
    }
  }

  if (!best) {
    // Last resort, still node-counted and deterministic: one long
    // forward search. In practice this never runs.
    consider(solveState(cloneState(cube), 50_000_000));
  }
  return best;
}

// ------------------------------------------------------------------ entry point

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(INPUT).sort()) {
  const cube = parseFacelets(readFileSync(join(INPUT, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const moves = solveCube(cube);
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(
    join(OUTPUT, id, 'solution.txt'),
    (moves ?? []).map(moveName).join(' ') + '\n',
  );
}
