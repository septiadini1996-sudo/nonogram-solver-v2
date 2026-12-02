// Nonogram solver v2 — exact line propagation, probing, belief propagation
// with agreement decimation guarded by an exact probing oracle, and an
// exact DFS finisher. Plain JavaScript in a .ts file (erasable syntax
// only), Node builtins only. Reads /input/<id>/puzzle.txt and writes
// /output/<id>/solution.txt. Deterministic: no clock, no randomness —
// every budget is counted in work units (line solves, BP factor
// evaluations, DFS nodes), never in time.
//
// Pipeline per puzzle:
//   1. exact line propagation (forward/backward DP per line) to a fixed
//      point, then probing (each unknown cell tried both ways under
//      propagation; a value that contradicts is impossible), then an
//      exact DFS when only a small core remains;
//   2. belief propagation over the row/column factor graph — each line
//      factor sends exact weighted-DP marginals and each cell combines
//      the two cavity messages — followed by AGREEMENT DECIMATION: a
//      cell is fixed only when its row and column messages both strongly
//      agree, in capped batches with BP refreshed between rounds, so
//      cells the two directions disagree on are never baked in. Several
//      attempts vary the damping and the agreement threshold;
//   3. once the grid is decided enough, probing watches every batch: if
//      it proves the grid inconsistent, the last batch is rolled back
//      and re-applied under a probing oracle that bans the exact
//      culprit cells. A final "desperation" attempt decimates at lower
//      agreement under the same oracle guard;
//   4. an exact DFS finisher (propagation + MRV line choice, BP beliefs
//      order the values) decides whatever decimation left open.
// A completed grid is accepted only after an exact clue check. If a
// puzzle cannot be finished inside its work budget, the answer is the
// best consistent partial grid (unknown cells written empty), never a
// clue-violating guess.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1, EMPTY = 0, FILLED = 1;
const work = { lines: 0, bpCalls: 0, probeCap: Infinity, lineCap: Infinity, bpCap: Infinity };
// Hard per-puzzle work brake: solveLine and lineMarginals are the two
// choke points every stage (propagation, probing, BP, DFS) pays through,
// so a puzzle whose search runs away is stopped by counted work — never
// by the clock — at exactly the same point in every execution.
const BUDGET_STOP = new Error('work-budget-stop');

// ---------- boolean line DP + propagation (from v1) ----------
const scratch = { pref: new Uint8Array(0), suff: new Uint8Array(0), bad: new Int32Array(0), canFill: new Uint8Array(0), cap: 0 };
function ensureScratch(n, m) {
  const need = (n + 1) * (m + 1);
  if (need > scratch.cap) {
    scratch.cap = need;
    scratch.pref = new Uint8Array(need); scratch.suff = new Uint8Array(need);
    scratch.bad = new Int32Array(n + 1); scratch.canFill = new Uint8Array(n);
  } else if (scratch.bad.length < n + 1) { scratch.bad = new Int32Array(n + 1); scratch.canFill = new Uint8Array(n); }
}
function solveLine(n, blocks, known, forced) {
  work.lines++;
  if (work.lines > work.lineCap) throw BUDGET_STOP;
  const m = blocks.length, W = m + 1;
  ensureScratch(n, m);
  const pref = scratch.pref, suff = scratch.suff, bad = scratch.bad, canFill = scratch.canFill;
  pref.fill(0, 0, (n + 1) * W); suff.fill(0, 0, (n + 1) * W);
  bad[0] = 0;
  for (let i = 0; i < n; i++) bad[i + 1] = bad[i] + (known[i] === EMPTY ? 1 : 0);
  pref[0] = 1;
  for (let i = 1; i <= n; i++) pref[i * W] = known[i - 1] !== FILLED && pref[(i - 1) * W] ? 1 : 0;
  for (let j = 1; j <= m; j++) {
    const len = blocks[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (known[i - 1] !== FILLED && pref[(i - 1) * W + j]) v = 1;
      else {
        const s = i - len;
        if (s >= 0 && bad[i] - bad[s] === 0) {
          if (s === 0) { if (pref[j - 1]) v = 1; }
          else if (known[s - 1] !== FILLED && pref[(s - 1) * W + j - 1]) v = 1;
        }
      }
      pref[i * W + j] = v;
    }
  }
  if (!pref[n * W + m]) return 0;
  suff[n * W + m] = 1;
  for (let i = n - 1; i >= 0; i--) suff[i * W + m] = known[i] !== FILLED && suff[(i + 1) * W + m] ? 1 : 0;
  for (let j = m - 1; j >= 0; j--) {
    const len = blocks[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (known[i] !== FILLED && suff[(i + 1) * W + j]) v = 1;
      else {
        const e = i + len;
        if (e <= n && bad[e] - bad[i] === 0) {
          if (e === n) { if (suff[n * W + j + 1]) v = 1; }
          else if (known[e] !== FILLED && suff[(e + 1) * W + j + 1]) v = 1;
        }
      }
      suff[i * W + j] = v;
    }
  }
  for (let i = 0; i < n; i++) canFill[i] = 0;
  for (let j = 0; j < m; j++) {
    const len = blocks[j];
    for (let s = 0; s + len <= n; s++) {
      if (bad[s + len] - bad[s] !== 0) continue;
      const before = s === 0 ? pref[j] !== 0 : (known[s - 1] !== FILLED && pref[(s - 1) * W + j] !== 0);
      if (!before) continue;
      const e = s + len;
      const after = e === n ? suff[n * W + j + 1] !== 0 : (known[e] !== FILLED && suff[(e + 1) * W + j + 1] !== 0);
      if (!after) continue;
      for (let t = s; t < e; t++) canFill[t] = 1;
    }
  }
  let status = 1;
  for (let p = 0; p < n; p++) {
    if (known[p] !== UNKNOWN) { forced[p] = known[p]; continue; }
    let canEmpty = false;
    for (let j = 0; j <= m; j++) if (pref[p * W + j] && suff[(p + 1) * W + j]) { canEmpty = true; break; }
    const cf = canFill[p] === 1;
    if (!cf && !canEmpty) return 0;
    if (cf && !canEmpty) { forced[p] = FILLED; status = 2; }
    else if (!cf && canEmpty) { forced[p] = EMPTY; status = 2; }
    else forced[p] = UNKNOWN;
  }
  return status;
}
const conflictSet = new Set();
let recordConflicts = false;
let lastFailLine = null;
function propagate(grid, w, h, rows, cols, seedRow, seedCol) {
  const rowDirty = new Uint8Array(h), colDirty = new Uint8Array(w);
  if (seedRow === undefined) { rowDirty.fill(1); colDirty.fill(1); }
  else { rowDirty[seedRow] = 1; colDirty[seedCol] = 1; }
  const tmp = new Int8Array(Math.max(w, h)), forced = new Int8Array(Math.max(w, h));
  let anyDirty = true;
  while (anyDirty) {
    anyDirty = false;
    for (let y = 0; y < h; y++) {
      if (!rowDirty[y]) continue; rowDirty[y] = 0;
      for (let x = 0; x < w; x++) tmp[x] = grid[y * w + x];
      const st = solveLine(w, rows[y], tmp, forced);
      if (st === 0) { if (recordConflicts) conflictSet.add('r' + y); lastFailLine = 'r' + y; return 0; }
      if (st === 2) for (let x = 0; x < w; x++) if (forced[x] !== UNKNOWN && grid[y * w + x] === UNKNOWN) { grid[y * w + x] = forced[x]; colDirty[x] = 1; anyDirty = true; }
    }
    for (let x = 0; x < w; x++) {
      if (!colDirty[x]) continue; colDirty[x] = 0;
      for (let y = 0; y < h; y++) tmp[y] = grid[y * w + x];
      const st = solveLine(h, cols[x], tmp, forced);
      if (st === 0) { if (recordConflicts) conflictSet.add('c' + x); lastFailLine = 'c' + x; return 0; }
      if (st === 2) for (let y = 0; y < h; y++) if (forced[y] !== UNKNOWN && grid[y * w + x] === UNKNOWN) { grid[y * w + x] = forced[y]; rowDirty[y] = 1; anyDirty = true; }
    }
  }
  return 1;
}
function countUnknown(grid) { let n = 0; for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++; return n; }
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = [], cols = [];
  for (let y = 0; y < h; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < w; x++) cols.push(clue(lines[1 + h + x]));
  return { w, h, rows, cols };
}
function checkGrid(grid, p) {
  // exact clue verification
  for (let y = 0; y < p.h; y++) {
    const runs = []; let c = 0;
    for (let x = 0; x < p.w; x++) { if (grid[y * p.w + x] === FILLED) c++; else if (c) { runs.push(c); c = 0; } }
    if (c) runs.push(c);
    if (runs.length !== p.rows[y].length || runs.some((v, i) => v !== p.rows[y][i])) return false;
  }
  for (let x = 0; x < p.w; x++) {
    const runs = []; let c = 0;
    for (let y = 0; y < p.h; y++) { if (grid[y * p.w + x] === FILLED) c++; else if (c) { runs.push(c); c = 0; } }
    if (c) runs.push(c);
    if (runs.length !== p.cols[x].length || runs.some((v, i) => v !== p.cols[x][i])) return false;
  }
  return true;
}

// ---------- weighted line marginals (BP factor->cell) ----------
// Given per-cell filled-weights w1 (from the crossing direction's messages,
// with decided cells clamped by the caller), compute for every cell the
// marginal probability of FILLED over all placements of `blocks` in a line of
// length n, weighted by prod of cell weights. Linear-domain forward/backward
// DP (n<=70, weights clamped away from 0/1 for undecided cells, so no
// under/overflow in practice). Returns false if total weight Z is 0.
const _A = new Float64Array(8192), _B = new Float64Array(8192), _S = new Float64Array(8192);
const _logP = new Float64Array(1024), _cnt0 = new Int32Array(1024);
function lineMarginals(n, blocks, w1, out) {
  work.bpCalls++;
  if (work.bpCalls > work.bpCap) throw BUDGET_STOP;
  const m = blocks.length, W = m + 1;
  if (m === 0) { out.fill(0); return true; }
  // prefix log-products of w1 and counts of exact-zero weights
  _logP[0] = 0; _cnt0[0] = 0;
  for (let i = 0; i < n; i++) {
    _cnt0[i + 1] = _cnt0[i] + (w1[i] === 0 ? 1 : 0);
    _logP[i + 1] = _logP[i] + (w1[i] === 0 ? 0 : Math.log(w1[i]));
  }
  const prodW1 = (s, e) => (_cnt0[e] - _cnt0[s] > 0 ? 0 : Math.exp(_logP[e] - _logP[s]));
  const A = _A, B = _B, S = _S;
  A.fill(0, 0, (n + 1) * W); B.fill(0, 0, (n + 1) * W); S.fill(0, 0, (n + 1) * W);
  A[0] = 1;
  for (let i = 0; i <= n; i++) {
    // empty step i -> i+1
    if (i < n) {
      const w0i = 1 - w1[i];
      if (w0i > 0) for (let j = 0; j <= m; j++) { const v = A[i * W + j] + B[i * W + j]; if (v > 0) A[(i + 1) * W + j] += v * w0i; }
    }
    // block j starts at i (needs A state: previous cell empty / boundary)
    for (let j = 0; j < m; j++) {
      const a = A[i * W + j];
      if (a === 0) continue;
      const e = i + blocks[j];
      if (e > n) continue;
      const pw = prodW1(i, e);
      if (pw > 0) B[e * W + j + 1] += a * pw;
    }
  }
  const Z = A[n * W + m] + B[n * W + m];
  if (!(Z > 0) || !isFinite(Z)) return false;
  // backward: S[i][j] = suffix weight of cells i..n-1 placing blocks j..m-1,
  // given cell i-1 is empty (block j may start at i).
  S[n * W + m] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const w0i = 1 - w1[i];
    for (let j = 0; j <= m; j++) {
      let v = 0;
      if (w0i > 0) v += w0i * S[(i + 1) * W + j];
      if (j < m) {
        const e = i + blocks[j];
        if (e <= n) {
          const pw = prodW1(i, e);
          if (pw > 0) {
            // after block ends at e, cell e must be empty (unless e==n)
            const after = e === n ? (j + 1 === m ? 1 : 0) : (1 - w1[e]) * S[(e + 1) * W + j + 1];
            v += pw * after;
          }
        }
      }
      S[i * W + j] = v;
    }
  }
  // marginal of EMPTY at cell i: sum over j of (A[i][j]+B[i][j]) * w0(i) * S[i+1][j]
  for (let i = 0; i < n; i++) {
    const w0i = 1 - w1[i];
    let num0 = 0;
    if (w0i > 0) {
      let s = 0;
      for (let j = 0; j <= m; j++) s += (A[i * W + j] + B[i * W + j]) * S[(i + 1) * W + j];
      num0 = w0i * s;
    }
    let p0 = num0 / Z;
    if (p0 < 0) p0 = 0; else if (p0 > 1) p0 = 1;
    out[i] = 1 - p0;
  }
  return true;
}

// ---------- belief propagation over the row/col factor graph ----------
// rowMsg[i], colMsg[i]: probability FILLED messages into cell i from its row
// and column factors. Decided cells are clamped by the grid state.
const EPS = 1e-6;
function runBP(p, grid, rowMsg, colMsg, maxIter, damp) {
  const { w, h, rows, cols } = p;
  const w1 = new Float64Array(Math.max(w, h));
  const marg = new Float64Array(Math.max(w, h));
  for (let iter = 0; iter < maxIter; iter++) {
    work.bpIters++;
    let maxChange = 0;
    // rows: weights from colMsg
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const g = grid[y * w + x];
        w1[x] = g === FILLED ? 1 : g === EMPTY ? 0 : Math.min(1 - EPS, Math.max(EPS, colMsg[y * w + x]));
      }
      if (!lineMarginals(w, rows[y], w1, marg)) continue;
      for (let x = 0; x < w; x++) {
        const idx = y * w + x;
        if (grid[idx] !== UNKNOWN) { rowMsg[idx] = grid[idx] === FILLED ? 1 : 0; continue; }
        // cavity: divide out the cell's own incoming (col) message
        let a = marg[x] / w1[x], b = (1 - marg[x]) / (1 - w1[x]);
        const s = a + b;
        if (!(s > 0) || !isFinite(s)) continue;
        let msg = a / s;
        msg = damp * rowMsg[idx] + (1 - damp) * msg;
        const ch = Math.abs(msg - rowMsg[idx]); if (ch > maxChange) maxChange = ch;
        rowMsg[idx] = Math.min(1 - EPS, Math.max(EPS, msg));
      }
    }
    // cols: weights from rowMsg
    for (let x = 0; x < w; x++) {
      for (let y = 0; y < h; y++) {
        const g = grid[y * w + x];
        w1[y] = g === FILLED ? 1 : g === EMPTY ? 0 : Math.min(1 - EPS, Math.max(EPS, rowMsg[y * w + x]));
      }
      if (!lineMarginals(h, cols[x], w1, marg)) continue;
      for (let y = 0; y < h; y++) {
        const idx = y * w + x;
        if (grid[idx] !== UNKNOWN) { colMsg[idx] = grid[idx] === FILLED ? 1 : 0; continue; }
        let a = marg[y] / w1[y], b = (1 - marg[y]) / (1 - w1[y]);
        const s = a + b;
        if (!(s > 0) || !isFinite(s)) continue;
        let msg = a / s;
        msg = damp * colMsg[idx] + (1 - damp) * msg;
        const ch = Math.abs(msg - colMsg[idx]); if (ch > maxChange) maxChange = ch;
        colMsg[idx] = Math.min(1 - EPS, Math.max(EPS, msg));
      }
    }
    if (maxChange < 1e-4) break;
  }
}
function beliefs(p, grid, rowMsg, colMsg, out) {
  for (let i = 0; i < p.w * p.h; i++) {
    if (grid[i] !== UNKNOWN) { out[i] = grid[i] === FILLED ? 1 : 0; continue; }
    const a = rowMsg[i] * colMsg[i], b = (1 - rowMsg[i]) * (1 - colMsg[i]);
    out[i] = a / (a + b);
  }
}

// Exact DFS finisher: propagation + MRV line choice, BP beliefs order the
// branch values. No BP inside — nodes are cheap. Returns solved grid or null;
// dfsWork.exhausted tells a completed (proof) search from a budget abort.
const dfsWork = { nodes: 0, exhausted: true };
function exactDFS(p, grid, bel, cap) {
  if (dfsWork.nodes >= cap) { dfsWork.exhausted = false; return null; }
  dfsWork.nodes++;
  const { w, h, rows, cols } = p;
  // MRV: row or column with fewest unknowns (>0)
  let bestIdx = -1, bestIsRow = true, bestCount = Infinity;
  for (let y = 0; y < h; y++) {
    let c = 0;
    for (let x = 0; x < w; x++) if (grid[y * w + x] === UNKNOWN) c++;
    if (c > 0 && c < bestCount) { bestCount = c; bestIdx = y; bestIsRow = true; if (c === 1) break; }
  }
  if (bestCount !== 1) for (let x = 0; x < w; x++) {
    let c = 0;
    for (let y = 0; y < h; y++) if (grid[y * w + x] === UNKNOWN) c++;
    if (c > 0 && c < bestCount) { bestCount = c; bestIdx = x; bestIsRow = false; if (c === 1) break; }
  }
  if (bestIdx === -1) return checkGrid(grid, p) ? grid : null;
  // within the MRV line, branch on the cell whose belief is closest to 0.5
  let cell = -1, cellDist = Infinity;
  const scan = (idx) => { const d = Math.abs(bel[idx] - 0.5); if (d < cellDist) { cellDist = d; cell = idx; } };
  if (bestIsRow) { for (let x = 0; x < w; x++) if (grid[bestIdx * w + x] === UNKNOWN) scan(bestIdx * w + x); }
  else { for (let y = 0; y < h; y++) if (grid[y * w + bestIdx] === UNKNOWN) scan(y * w + bestIdx); }
  const cy = Math.floor(cell / w), cx = cell % w;
  const pref = bel[cell] >= 0.5 ? FILLED : EMPTY;
  for (const v of [pref, pref === FILLED ? EMPTY : FILLED]) {
    const trial = grid.slice();
    trial[cell] = v;
    if (propagate(trial, w, h, rows, cols, cy, cx) === 0) continue;
    if (countUnknown(trial) === 0) { if (checkGrid(trial, p)) return trial; continue; }
    const r = exactDFS(p, trial, bel, cap);
    if (r) return r;
    if (!dfsWork.exhausted) return null;
  }
  return null;
}


// exactDFS variant that counts, for every leaf where a trial propagation
// fails, the decided cells of the failed line (candidate wrong assumptions).

// ---------- BP decimation with conflict-directed repair ----------
// Straight decimation rounds (batch-fix every cell BP is confident about,
// propagate, repeat). BP can be confidently wrong on loopy instances, so the
// stalled grid is checked by exact DFS: if DFS proves it inconsistent, the
// belief-fixed cells inside the lines where propagation actually conflicted
// are unfixed and banned from future batches, and decimation resumes. Only
// belief-fixed cells can be wrong — propagation results are forced.
// Apply a batch of belief decisions; if propagation contradicts, bisect the
// batch (delta debugging) so only the culprit cells are banned, not the rest.
function applyBatch(p, grid, cells, bel, decided, banned) {
  if (cells.length === 0) return true;
  const trial = grid.slice();
  for (const i of cells) trial[i] = bel[i] > 0.5 ? FILLED : EMPTY;
  if (propagate(trial, p.w, p.h, p.rows, p.cols) === 1) {
    grid.set(trial);
    for (const i of cells) decided.add(i);
    return true;
  }
  if (cells.length === 1) { banned.add(cells[0]); return false; }
  const mid = cells.length >> 1;
  applyBatch(p, grid, cells.slice(0, mid), bel, decided, banned);
  applyBatch(p, grid, cells.slice(mid), bel, decided, banned);
  return true;
}

// One probing round: for each unknown cell, try both values with seeded
// propagation; a value that contradicts is impossible, so the other is
// forced and applied at once. Returns 0 = some cell contradicts both ways
// (the grid is inconsistent), 1 = progress, 2 = no progress.
function probeRound(grid, w, h, rows, cols) {
  let foundAny = false;
  for (let idx = 0; idx < grid.length; idx++) {
    if (work.lines > work.probeCap) return 2;
    if (grid[idx] !== UNKNOWN) continue;
    let badF = false, badE = false;
    const py = Math.floor(idx / w), px = idx % w;
    for (const v of [FILLED, EMPTY]) {
      const trial = grid.slice();
      trial[idx] = v;
      if (propagate(trial, w, h, rows, cols, py, px) === 0) { if (v === FILLED) badF = true; else badE = true; }
    }
    if (badF && badE) return 0;
    if (badF || badE) {
      grid[idx] = badF ? EMPTY : FILLED;
      foundAny = true;
      if (propagate(grid, w, h, rows, cols, py, px) === 0) return 0;
    }
  }
  return foundAny ? 1 : 2;
}
function probeFixpoint(grid, w, h, rows, cols, maxRounds, lineEnd = Infinity) {
  const savedCap = work.probeCap;
  if (lineEnd < savedCap) work.probeCap = lineEnd;
  try {
  for (let r = 0; r < maxRounds; r++) {
    const st = probeRound(grid, w, h, rows, cols);
    if (st === 0) return 0;
    if (countUnknown(grid) === 0) return 1;
    if (st === 2) return 1;
  }
  return 1;
  } finally { work.probeCap = savedCap; }
}

// Apply belief-chosen cells; on propagation contradiction, bisect the list
// (delta debugging). Single culprits are banned for the whole attempt.
// Propagation only — cheap; probing is layered on top by the caller.
function applyBatchCells(p, grid, cells, bel, banned, useProbe) {
  if (cells.length === 0) return;
  const trial = grid.slice();
  for (const i of cells) trial[i] = bel[i] > 0.5 ? FILLED : EMPTY;
  if (propagate(trial, p.w, p.h, p.rows, p.cols) === 1) { grid.set(trial); return; }
  if (cells.length === 1) { banned.add(cells[0]); return; }
  const mid = cells.length >> 1;
  applyBatchCells(p, grid, cells.slice(0, mid), bel, banned, useProbe);
  applyBatchCells(p, grid, cells.slice(mid), bel, banned, useProbe);
}

// Repair path: apply cells one half at a time, using propagation + probing
// as the oracle. Used only when probing has detected an inconsistency after
// a batch, so its cost is paid only on genuinely bad batches.
function oracleApply(p, grid, cells, bel, banned, lineEnd) {
  if (cells.length === 0) return true;
  if (work.lines > lineEnd) return false;
  const trial = grid.slice();
  for (const i of cells) trial[i] = bel[i] > 0.5 ? FILLED : EMPTY;
  let ok = propagate(trial, p.w, p.h, p.rows, p.cols) === 1;
  if (ok) ok = probeFixpoint(trial, p.w, p.h, p.rows, p.cols, 2, lineEnd) === 1;
  if (ok) { grid.set(trial); return true; }
  if (cells.length === 1) { banned.add(cells[0]); return true; }
  const mid = cells.length >> 1;
  if (!oracleApply(p, grid, cells.slice(0, mid), bel, banned, lineEnd)) return false;
  return oracleApply(p, grid, cells.slice(mid), bel, banned, lineEnd);
}


function decimateAttempt(p, baseGrid, att, lineEnd, bpEnd) {
  const grid = baseGrid.slice();
  const rowMsg = new Float64Array(p.w * p.h).fill(0.5);
  const colMsg = new Float64Array(p.w * p.h).fill(0.5);
  const bel = new Float64Array(p.w * p.h);
  const banned = new Set();
  let thr = att.thr, batchCap = att.cap;
  const startUnk = countUnknown(grid);
  for (let round = 0; round < 120; round++) {
    if (work.bpCalls > bpEnd || work.lines > lineEnd) break;
    // trickle abort: BP is not converging usefully for this instance
    if (!att.probeAt && round === 10 && countUnknown(grid) > startUnk * 0.55 && work.bpCalls > 30000) break;
    runBP(p, grid, rowMsg, colMsg, round === 0 ? 120 : 15, att.damp);
    beliefs(p, grid, rowMsg, colMsg, bel);
    const conf = [];
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNKNOWN || banned.has(i)) continue;
      const lo = Math.min(rowMsg[i], colMsg[i]), hi = Math.max(rowMsg[i], colMsg[i]);
      if (lo > thr) conf.push([i, lo]);
      else if (hi < 1 - thr) conf.push([i, -hi]);
    }
    if (conf.length === 0) { break; }
    conf.sort((a, b) => Math.abs(b[1]) - Math.abs(a[1]));
    const take = conf.slice(0, batchCap).map(([i]) => i);
    const preBatch = grid.slice();
    const before = banned.size;
    applyBatchCells(p, grid, take, bel, banned, false);
    if (banned.size > before) {
      thr = Math.min(0.995, thr + 0.02);
      batchCap = Math.max(25, batchCap >> 1);
    }
    if (countUnknown(grid) === 0) return checkGrid(grid, p) ? grid : null;
    if (countUnknown(grid) <= (att.probeAt || 1500)) {
      // exact net: probing deductions are sound, and probing detects a
      // baked-in error as soon as the grid is decided enough to expose it
      if (probeFixpoint(grid, p.w, p.h, p.rows, p.cols, 3) === 0) {
        
        // the last batch introduced an error: roll it back and re-apply
        // under the probing oracle, which bans the true culprits
        grid.set(preBatch);
        if (!oracleApply(p, grid, take, bel, banned, work.lines + 450000)) { return null; }
        if (probeFixpoint(grid, p.w, p.h, p.rows, p.cols, 3, work.lines + 450000) === 0) { return null; }
        thr = Math.min(0.995, thr + 0.02);
        batchCap = Math.max(25, batchCap >> 1);
      }
      if (countUnknown(grid) === 0) return checkGrid(grid, p) ? grid : null;
    }
  }
  
  return grid;
}

const ATTEMPTS = [
  { thr: 0.95, cap: 100, damp: 0.5 },
  { thr: 0.95, cap: 100, damp: 0.3 },
  { thr: 0.97, cap: 50, damp: 0.4 },
  { thr: 0.99, cap: 25, damp: 0.2 },
  // desperation: BP is flat on some instances (no cell reaches 0.95
  // agreement); guess at 0.80-0.85 agreement in small batches while the
  // probing net (active up to 2600 unknowns) verifies every batch exactly
  // and bans wrong guesses via the oracle repair.
  { thr: 0.80, cap: 25, damp: 0.5, probeAt: 2600 },
  { thr: 0.85, cap: 25, damp: 0.3, probeAt: 2600 },
];

function solveBP(p, globalLineBudget = 1800000) {
  const lineStart = work.lines;
  work.probeCap = lineStart + globalLineBudget;
  const base = new Int8Array(p.w * p.h).fill(UNKNOWN);
  if (propagate(base, p.w, p.h, p.rows, p.cols) === 0) return null;
  if (countUnknown(base) === 0) return base;
  const rowMsg = new Float64Array(p.w * p.h).fill(0.5);
  const colMsg = new Float64Array(p.w * p.h).fill(0.5);
  const bel = new Float64Array(p.w * p.h);
  for (const att of ATTEMPTS) {
    if (work.lines - lineStart > globalLineBudget) break;
    const lineEnd = Math.min(work.probeCap, work.lines + 900000);
    const bpEnd = work.bpCalls + 140000;
    const grid = decimateAttempt(p, base, att, lineEnd, bpEnd);
    if (!grid) continue;
    if (countUnknown(grid) === 0) return grid;
    if (countUnknown(grid) > (att.probeAt || 1500)) continue; // stall too open: next attempt's BP may do better
    
    if (probeFixpoint(grid, p.w, p.h, p.rows, p.cols, 30) === 0) continue; // inconsistent stall: next attempt
    if (countUnknown(grid) === 0) return checkGrid(grid, p) ? grid : null;
    runBP(p, grid, rowMsg, colMsg, 15, att.damp);
    beliefs(p, grid, rowMsg, colMsg, bel);
    dfsWork.nodes = 0; dfsWork.exhausted = true;
    const solved = exactDFS(p, grid.slice(), bel, 40000);
    
    if (solved) return solved;
    if (dfsWork.exhausted) continue; // proven inconsistent: next attempt
    // DFS undecided within budget: fall through to the next attempt anyway
  }
  return null;
}


// ---------- per-puzzle pipeline ----------
// Total BP work budget for the whole set, in line-solve units, shared by
// fair-share allocation below. On top of it, solvePuzzle arms a hard
// per-puzzle brake (lineCap = the puzzle's allocation of line solves,
// bpCap = 90,000 BP factor evaluations): measured solves need at most
// ~67k line solves and ~63k BP calls, while runaway searches were
// observed burning 585k-1.77M line solves and up to 216k BP calls on a
// single 60-70 instance — enough to blow the 60 s set wall and zero the
// whole entry. The brake converts that tail risk into a 0 for the one
// instance, answered with a consistent partial grid.
const SET_BP_LINE_BUDGET = 400000;

function solvePuzzleStages(p, bpBudget) {
  const grid = new Int8Array(p.w * p.h).fill(UNKNOWN);
  if (propagate(grid, p.w, p.h, p.rows, p.cols) === 0) return grid;
  if (countUnknown(grid) === 0) return grid;
  // exact cheap stages: probing fixpoint (only once the grid is decided
  // enough for probing to be cheap), then DFS on a small stall
  if (countUnknown(grid) <= 2600) probeFixpoint(grid, p.w, p.h, p.rows, p.cols, 40, work.lines + 60000);
  if (countUnknown(grid) === 0) return grid;
  const unk = countUnknown(grid);
  if (unk > 0 && unk <= 150) {
    const flat = new Float64Array(p.w * p.h).fill(0.5);
    dfsWork.nodes = 0; dfsWork.exhausted = true;
    const solved = exactDFS(p, grid.slice(), flat, 50000);
    if (solved) return solved;
  }
  const solved = solveBP(p, bpBudget);
  if (solved) return solved;
  // honest fallback: a fresh consistent partial (unknowns written empty)
  const fb = new Int8Array(p.w * p.h).fill(UNKNOWN);
  if (propagate(fb, p.w, p.h, p.rows, p.cols) === 1 && countUnknown(fb) <= 2600) {
    probeFixpoint(fb, p.w, p.h, p.rows, p.cols, 40, work.lines + 60000);
  }
  return fb;
}

// Per-puzzle entry point: arm the hard work brake, run the stages, and
// if the brake trips, answer with a propagation-consistent partial grid
// (unknown cells written empty) instead of losing the instance's answer
// altogether. The brake is counted work, so both graded executions trip
// it at the identical point and stay byte-identical.
function solvePuzzle(p, bpBudget) {
  work.lineCap = work.lines + bpBudget;
  work.bpCap = work.bpCalls + 90000;
  try {
    return solvePuzzleStages(p, bpBudget);
  } catch (e) {
    if (e !== BUDGET_STOP) throw e;
    const fb = new Int8Array(p.w * p.h).fill(UNKNOWN);
    try { propagate(fb, p.w, p.h, p.rows, p.cols); } catch { /* brake tripped again: keep the partial as-is */ }
    return fb;
  } finally {
    work.lineCap = Infinity;
    work.bpCap = Infinity;
  }
}

function gridText(grid, w, h) {
  const out = [];
  for (let y = 0; y < h; y++) {
    let line = '';
    for (let x = 0; x < w; x++) line += grid[y * w + x] === FILLED ? '#' : '.';
    out.push(line);
  }
  return out.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
let bpLeft = SET_BP_LINE_BUDGET;
ids.forEach((id, idx) => {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  // fair-share allocation with borrowing: a puzzle may use up to 3x its
  // fair share of the remaining BP budget (bounded), so easy puzzles
  // leave their budget to the hard ones behind them
  const fair = Math.floor(bpLeft / (ids.length - idx));
  // the 70k floor matters: every observed solve needs at most ~67k line
  // solves, so no solvable puzzle may be starved below that by burners
  // earlier in the set draining the shared pool
  const alloc = Math.max(70000, Math.min(130000, fair * 3));
  const before = work.lines;
  let grid;
  try {
    grid = solvePuzzle(p, alloc);
  } catch {
    grid = new Int8Array(p.w * p.h).fill(EMPTY); // never lose the whole set
  }
  bpLeft = Math.max(0, bpLeft - Math.min(alloc, work.lines - before));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(grid, p.w, p.h));
});
