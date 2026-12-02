import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

interface Puzzle {
  w: number;
  h: number;
  rows: Int32Array[];
  cols: Int32Array[];
  rowSum: Int16Array;
  colSum: Int16Array;
}

function parsePuzzle(txt: string): Puzzle {
  const lines = txt.trim().split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const parseClue = (s: string) => {
    const nums = s.trim().split(/\s+/).map(Number);
    return nums.length === 1 && nums[0] === 0 ? new Int32Array(0) : Int32Array.from(nums);
  };
  const rows: Int32Array[] = [];
  const cols: Int32Array[] = [];
  const rowSum = new Int16Array(h);
  const colSum = new Int16Array(w);
  for (let r = 0; r < h; r++) {
    const c = parseClue(lines[1 + r]);
    rows.push(c);
    let s = 0; for (let i = 0; i < c.length; i++) s += c[i];
    rowSum[r] = s;
  }
  for (let c = 0; c < w; c++) {
    const cl = parseClue(lines[1 + h + c]);
    cols.push(cl);
    let s = 0; for (let i = 0; i < cl.length; i++) s += cl[i];
    colSum[c] = s;
  }
  return { w, h, rows, cols, rowSum, colSum };
}

const MAX_L = 128;
const MAX_K = 68;
const lineBuf = new Uint8Array(MAX_L);
const prefE = new Int16Array(MAX_L + 1);
const prefF = new Int16Array(MAX_L + 1);
const fwd = new Uint8Array((MAX_K + 1) * (MAX_L + 1));
const bwd = new Uint8Array((MAX_K + 1) * (MAX_L + 1));
const canE = new Uint8Array(MAX_L);
const canFDiff = new Int16Array(MAX_L + 2);
const minStart = new Int16Array(MAX_K);
const maxStart = new Int16Array(MAX_K);

// Cell encoding: 3 = unknown, 1 = empty (.), 2 = filled (#)
// Returns: -1 on contradiction, else number of newly deduced cells
function solveLine(L: number, clue: Int32Array): number {
  const K = clue.length;
  prefE[0] = 0;
  prefF[0] = 0;
  for (let i = 0; i < L; i++) {
    const v = lineBuf[i];
    prefE[i + 1] = prefE[i] + (v === 1 ? 1 : 0);
    prefF[i + 1] = prefF[i] + (v === 2 ? 1 : 0);
  }
  if (K === 0) {
    if (prefF[L] > 0) return -1;
    let ch = 0;
    for (let i = 0; i < L; i++) if (lineBuf[i] === 3) { lineBuf[i] = 1; ch++; }
    return ch;
  }

  let acc = 0;
  for (let k = 0; k < K; k++) {
    minStart[k] = acc;
    acc += clue[k] + 1;
  }
  let rem = L;
  for (let k = K - 1; k >= 0; k--) {
    rem -= clue[k];
    maxStart[k] = rem;
    rem--;
  }
  if (minStart[0] > maxStart[0]) return -1;

  const stride = L + 1;
  fwd[0] = 1;
  for (let i = 1; i <= L; i++) {
    fwd[i] = (fwd[i - 1] && lineBuf[i - 1] !== 2) ? 1 : 0;
  }
  for (let k = 1; k <= K; k++) {
    const len = clue[k - 1];
    const rowOff = k * stride;
    const prevOff = (k - 1) * stride;
    const lo = minStart[k - 1] + len;
    const hi = maxStart[k - 1] + len;
    for (let i = 0; i < lo; i++) fwd[rowOff + i] = 0;
    for (let i = lo; i <= L; i++) {
      let ok = (i > lo && lineBuf[i - 1] !== 2 && fwd[rowOff + i - 1]) ? 1 : 0;
      if (!ok && i <= hi) {
        const s = i - len;
        if (prefE[i] === prefE[s]) {
          if (k === 1) {
            if (prefF[s] === 0) ok = 1;
          } else if (lineBuf[s - 1] !== 2 && fwd[prevOff + s - 1]) {
            ok = 1;
          }
        }
      }
      fwd[rowOff + i] = ok;
    }
  }
  if (!fwd[K * stride + L]) return -1;

  const lastOff = K * stride;
  bwd[lastOff + L] = 1;
  for (let i = L - 1; i >= 0; i--) {
    bwd[lastOff + i] = (bwd[lastOff + i + 1] && lineBuf[i] !== 2) ? 1 : 0;
  }
  for (let k = K - 1; k >= 0; k--) {
    const len = clue[k];
    const rowOff = k * stride;
    const nextOff = (k + 1) * stride;
    const lo = minStart[k];
    const hi = maxStart[k];
    for (let i = hi + 1; i <= L; i++) bwd[rowOff + i] = 0;
    for (let i = hi; i >= 0; i--) {
      let ok = (i < hi && lineBuf[i] !== 2 && bwd[rowOff + i + 1]) ? 1 : 0;
      if (!ok && i >= lo) {
        const e = i + len;
        if (prefE[e] === prefE[i]) {
          if (k === K - 1) {
            if (prefF[L] === prefF[e]) ok = 1;
          } else if (lineBuf[e] !== 2 && bwd[nextOff + e + 1]) {
            ok = 1;
          }
        }
      }
      bwd[rowOff + i] = ok;
    }
  }

  for (let i = 0; i < L; i++) { canE[i] = 0; canFDiff[i] = 0; }
  canFDiff[L] = 0;

  for (let i = 0; i < L; i++) {
    if (lineBuf[i] === 2) continue;
    for (let k = 0; k <= K; k++) {
      if (fwd[k * stride + i] && bwd[k * stride + i + 1]) { canE[i] = 1; break; }
    }
  }

  for (let k = 0; k < K; k++) {
    const len = clue[k];
    const prevOff = k * stride;
    const nextOff = (k + 1) * stride;
    const lo = minStart[k];
    const hi = maxStart[k];
    for (let s = lo; s <= hi; s++) {
      const e = s + len;
      if (prefE[e] !== prefE[s]) continue;
      if (k === 0) { if (prefF[s] !== 0) continue; }
      else { if (lineBuf[s - 1] === 2 || !fwd[prevOff + s - 1]) continue; }
      if (k === K - 1) { if (prefF[L] !== prefF[e]) continue; }
      else { if (lineBuf[e] === 2 || !bwd[nextOff + e + 1]) continue; }
      canFDiff[s]++;
      canFDiff[e]--;
    }
  }

  let ch = 0;
  let fillAcc = 0;
  for (let i = 0; i < L; i++) {
    fillAcc += canFDiff[i];
    if (lineBuf[i] === 3) {
      const eOk = canE[i] !== 0;
      const fOk = fillAcc > 0;
      if (!eOk && !fOk) return -1;
      if (eOk && !fOk) { lineBuf[i] = 1; ch++; }
      else if (!eOk && fOk) { lineBuf[i] = 2; ch++; }
    }
  }
  return ch;
}

function luby(i: number): number {
  let k = 1;
  while ((1 << k) - 1 < i) k++;
  if (i === (1 << k) - 1) return 1 << (k - 1);
  return luby(i - (1 << (k - 1)) + 1);
}

function solvePuzzle(p: Puzzle): Uint8Array {
  const { w, h, rows, cols, rowSum, colSum } = p;
  const N = w * h;
  const grid = new Uint8Array(N);
  grid.fill(3);

  const dirtyR = new Uint8Array(h);
  const dirtyC = new Uint8Array(w);
  const rowWeight = new Float64Array(h).fill(1);
  const colWeight = new Float64Array(w).fill(1);
  const rowSlack = new Int16Array(h);
  const colSlack = new Int16Array(w);
  for (let r = 0; r < h; r++) rowSlack[r] = w - (rowSum[r] + Math.max(0, rows[r].length - 1));
  for (let c = 0; c < w; c++) colSlack[c] = h - (colSum[c] + Math.max(0, cols[c].length - 1));
  let workOps = 0;
  const WORK_LIMIT = 100_000_000;

  function propagate(g: Uint8Array, initR: number, initC: number, recordWeight: boolean): number {
    if (initR < 0) { dirtyR.fill(1); dirtyC.fill(1); }
    else { dirtyR.fill(0); dirtyC.fill(0); dirtyR[initR] = 1; dirtyC[initC] = 1; }
    let totalDeduced = 0;
    let progress = true;
    while (progress) {
      progress = false;
      for (let r = 0; r < h; r++) {
        if (!dirtyR[r]) continue;
        dirtyR[r] = 0;
        workOps += w * (rows[r].length + 1);
        const off = r * w;
        for (let c = 0; c < w; c++) lineBuf[c] = g[off + c];
        const ch = solveLine(w, rows[r]);
        if (ch < 0) {
          if (recordWeight) rowWeight[r] += 1;
          return -1;
        }
        if (ch > 0) {
          totalDeduced += ch;
          progress = true;
          for (let c = 0; c < w; c++) {
            if (g[off + c] !== lineBuf[c]) {
              g[off + c] = lineBuf[c];
              dirtyC[c] = 1;
            }
          }
        }
      }
      for (let c = 0; c < w; c++) {
        if (!dirtyC[c]) continue;
        dirtyC[c] = 0;
        workOps += h * (cols[c].length + 1);
        for (let r = 0; r < h; r++) lineBuf[r] = g[r * w + c];
        const ch = solveLine(h, cols[c]);
        if (ch < 0) {
          if (recordWeight) colWeight[c] += 1;
          return -1;
        }
        if (ch > 0) {
          totalDeduced += ch;
          progress = true;
          for (let r = 0; r < h; r++) {
            if (g[r * w + c] !== lineBuf[r]) {
              g[r * w + c] = lineBuf[r];
              dirtyR[r] = 1;
            }
          }
        }
      }
    }
    return totalDeduced;
  }

  function pickCell(g: Uint8Array, seed: number): { idx: number; val: number } {
    const rUnk = new Int16Array(h);
    const cUnk = new Int16Array(w);
    const rFil = new Int16Array(h);
    const cFil = new Int16Array(w);
    for (let r = 0; r < h; r++) {
      const off = r * w;
      for (let c = 0; c < w; c++) {
        const v = g[off + c];
        if (v === 3) { rUnk[r]++; cUnk[c]++; }
        else if (v === 2) { rFil[r]++; cFil[c]++; }
      }
    }
    let bestIdx = -1;
    let bestScore = -1e18;
    let bestVal = 2;
    for (let r = 0; r < h; r++) {
      if (rUnk[r] === 0) continue;
      const off = r * w;
      const rRemF = rowSum[r] - rFil[r];
      const rP = rRemF / rUnk[r];
      const rRemE = rUnk[r] - rRemF;
      const rEntropy = Math.min(rRemF, rRemE);
      const rTight = rowWeight[r] / (rEntropy + rowSlack[r] * 0.25 + 1);
      for (let c = 0; c < w; c++) {
        const idx = off + c;
        if (g[idx] !== 3) continue;
        const cRemF = colSum[c] - cFil[c];
        const cP = cRemF / cUnk[c];
        const cRemE = cUnk[c] - cRemF;
        const cEntropy = Math.min(cRemF, cRemE);
        const cTight = colWeight[c] / (cEntropy + colSlack[c] * 0.25 + 1);
        // Frontier bonus: adjacent to board edge or already-known cell
        let frontier = 0;
        if (r === 0 || g[idx - w] !== 3) frontier++;
        if (r + 1 === h || g[idx + w] !== 3) frontier++;
        if (c === 0 || g[idx - 1] !== 3) frontier++;
        if (c + 1 === w || g[idx + 1] !== 3) frontier++;
        const p = 0.5 * (rP + cP);
        const polar = Math.abs(p - 0.5);
        const tie = (((idx * 2654435761) ^ (seed * 2246822519)) >>> 0) * 1e-12;
        const score = Math.max(rTight, cTight) * 300 + (rTight + cTight) * 150 + frontier * 12 + polar * 10 + tie;
        if (score > bestScore) {
          bestScore = score;
          bestIdx = idx;
          bestVal = (seed & 1) ? (p >= 0.5 ? 2 : 1) : (p >= 0.5 ? 1 : 2);
        }
      }
    }
    return { idx: bestIdx, val: bestVal };
  }

  function rootProbe(g: Uint8Array): Uint8Array | null {
    // One fast pass of probing on top 24 candidates at root only
    const rUnk = new Int16Array(h);
    const cUnk = new Int16Array(w);
    let unk = 0;
    for (let r = 0; r < h; r++) {
      const off = r * w;
      for (let c = 0; c < w; c++) if (g[off + c] === 3) { rUnk[r]++; cUnk[c]++; unk++; }
    }
    if (unk === 0) return g;
    const cands: number[] = [];
    const scs: number[] = [];
    for (let r = 0; r < h; r++) {
      if (!rUnk[r]) continue;
      const off = r * w;
      for (let c = 0; c < w; c++) {
        const idx = off + c;
        if (g[idx] !== 3) continue;
        let adj = 0;
        if (r > 0 && g[idx - w] !== 3) adj++;
        if (r + 1 < h && g[idx + w] !== 3) adj++;
        if (c > 0 && g[idx - 1] !== 3) adj++;
        if (c + 1 < w && g[idx + 1] !== 3) adj++;
        cands.push(idx);
        scs.push(adj * 1000 - Math.min(rUnk[r], cUnk[c]) * 20 - (rUnk[r] + cUnk[c]) * 5);
      }
    }
    const ord = Int32Array.from({ length: cands.length }, (_, i) => i);
    ord.sort((a, b) => scs[b] - scs[a] || cands[a] - cands[b]);
    const lim = Math.min(24, ord.length);
    for (let i = 0; i < lim && workOps < WORK_LIMIT * 0.25; i++) {
      const idx = cands[ord[i]];
      if (g[idx] !== 3) continue;
      const r = (idx / w) | 0;
      const c = idx - r * w;
      const gF = g.slice();
      gF[idx] = 2;
      if (propagate(gF, r, c, false) < 0) {
        g[idx] = 1;
        if (propagate(g, r, c, false) < 0) return null;
        continue;
      }
      const gE = g.slice();
      gE[idx] = 1;
      if (propagate(gE, r, c, false) < 0) {
        g[idx] = 2;
        if (propagate(g, r, c, false) < 0) return null;
        continue;
      }
      let common = 0;
      for (let j = 0; j < N; j++) {
        if (g[j] === 3 && gF[j] === gE[j] && gF[j] !== 3) { g[j] = gF[j]; common++; }
      }
      if (common > 0 && propagate(g, -1, -1, false) < 0) return null;
    }
    return g;
  }

  if (propagate(grid, -1, -1, false) < 0) return grid;
  let unk0 = 0;
  for (let i = 0; i < N; i++) if (grid[i] === 3) unk0++;
  if (unk0 === 0) return grid;
  if (unk0 <= 1200) {
    const probed = rootProbe(grid);
    if (!probed) return grid;
  }

  // Check if already solved
  let solved = true;
  for (let i = 0; i < N; i++) if (grid[i] === 3) { solved = false; break; }
  if (solved) return grid;

  // Iterative deepening / Luby restarts with conflict-driven wdeg
  let restartIdx = 1;
  while (workOps < WORK_LIMIT) {
    const curRestart = restartIdx++;
    const conflictLimit = luby(curRestart) * 16;
    let conflicts = 0;
    let aborted = false;

    function dfs(g: Uint8Array, depth: number): Uint8Array | null {
      if (workOps >= WORK_LIMIT || conflicts >= conflictLimit) { aborted = true; return null; }
      const { idx, val } = pickCell(g, curRestart);
      if (idx < 0) return g;
      const r = (idx / w) | 0;
      const c = idx - r * w;

      const g1 = g.slice();
      g1[idx] = val;
      if (propagate(g1, r, c, true) >= 0) {
        const res = dfs(g1, depth + 1);
        if (res) return res;
        if (aborted) return null;
      } else {
        conflicts++;
        if (depth === 0) {
          // Permanent root deduction!
          grid[idx] = val === 2 ? 1 : 2;
          propagate(grid, r, c, false);
        }
      }

      if (workOps >= WORK_LIMIT || conflicts >= conflictLimit) { aborted = true; return null; }
      const val2 = val === 2 ? 1 : 2;
      const g2 = g.slice();
      g2[idx] = val2;
      if (propagate(g2, r, c, true) >= 0) {
        const res = dfs(g2, depth + 1);
        if (res) return res;
        if (aborted) return null;
      } else {
        conflicts++;
        if (depth === 0) {
          grid[idx] = val;
          propagate(grid, r, c, false);
        }
      }
      return null;
    }

    const res = dfs(grid.slice(), 0);
    if (res) return res;
    if (!aborted) break; // Unsatisfiable (should not happen)
  }

  return grid;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const txt = readFileSync(join(I, id, 'puzzle.txt'), 'utf8');
  const p = parsePuzzle(txt);
  const sol = solvePuzzle(p);
  const lines: string[] = [];
  for (let r = 0; r < p.h; r++) {
    let row = '';
    const off = r * p.w;
    for (let c = 0; c < p.w; c++) row += sol[off + c] === 2 ? '#' : '.';
    lines.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
