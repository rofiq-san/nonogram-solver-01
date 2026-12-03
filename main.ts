// Nonogram solver: exact line propagation (forward/backward DP over block
// placements) to a fixed point, then depth-first search branching over whole
// line placements when a line has few placements left, otherwise over a
// single cell. Deterministic: work is budgeted by line-solve count only,
// never by wall clock, and every choice order is fixed.
// Node 22, no dependencies, no network, no clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

type Status = 'solved' | 'stuck' | 'contradiction';

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const parts = lines[0]!.trim().split(/\s+/).map(Number);
  const width = parts[0]!;
  const height = parts[1]!;
  const clue = (s: string): number[] => {
    const t = s.trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

class Solver {
  W: number;
  H: number;
  rows: number[][];
  cols: number[][];
  work = 0;
  limit: number;
  // Scratch, reused so a line solve allocates nothing.
  fwd: Uint8Array;
  bwd: Uint8Array;
  canEmpty: Uint8Array;
  fillMark: Int32Array;
  cnt: Uint32Array;
  rowBuf: Int8Array;
  rowOut: Int8Array;
  colBuf: Int8Array;
  colOut: Int8Array;
  emptyPref: Int32Array;
  filledPref: Int32Array;

  constructor(p: Puzzle, limit: number) {
    this.W = p.width;
    this.H = p.height;
    this.rows = p.rows;
    this.cols = p.cols;
    this.limit = limit;
    const maxL = Math.max(p.width, p.height) + 2;
    const maxK = 40;
    this.fwd = new Uint8Array((maxK + 1) * (maxL + 1));
    this.bwd = new Uint8Array((maxK + 1) * (maxL + 2));
    this.canEmpty = new Uint8Array(maxL);
    this.fillMark = new Int32Array(maxL + 1);
    this.cnt = new Uint32Array((maxK + 1) * (maxL + 1));
    this.rowBuf = new Int8Array(p.width);
    this.rowOut = new Int8Array(p.width);
    this.colBuf = new Int8Array(p.height);
    this.colOut = new Int8Array(p.height);
    this.emptyPref = new Int32Array(Math.max(p.width, p.height) + 1);
    this.filledPref = new Int32Array(Math.max(p.width, p.height) + 1);
  }

  // Solve one line exactly: write into out the cells every consistent
  // placement agrees on. Return false on contradiction.
  solveLine(line: Int8Array, clue: number[], out: Int8Array): boolean {
    this.work++;
    const L = line.length;
    const k = clue.length;
    const W1 = L + 1;
    const W2 = L + 2;
    const fwd = this.fwd;
    const bwd = this.bwd;
    // Prefix counts of EMPTY / FILLED for O(1) segment tests (reused scratch).
    const emptyPref = this.emptyPref;
    const filledPref = this.filledPref;
    for (let i = 0; i < L; i++) {
      emptyPref[i + 1] = emptyPref[i]! + (line[i] === EMPTY ? 1 : 0);
      filledPref[i + 1] = filledPref[i]! + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a: number, b: number): boolean => emptyPref[b]! - emptyPref[a]! === 0;
    const noFilled = (a: number, b: number): boolean => filledPref[b]! - filledPref[a]! === 0;
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      fwd[j * W1] = 0;
      const len = clue[j - 1]!;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[j * W1 + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[(j - 1) * W1 + s - 1] === 1;
        }
        fwd[j * W1 + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    for (let i = 0; i <= L + 1; i++) bwd[k * W2 + i] = i >= L || noFilled(i, L) ? 1 : 0;
    for (let j = 0; j < k; j++) {
      bwd[j * W2 + L] = 0;
      bwd[j * W2 + L + 1] = 0;
    }
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j]!;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        }
        bwd[j * W2 + i] = ok ? 1 : 0;
      }
    }
    for (let c = 0; c < L; c++) {
      this.canEmpty[c] = 0;
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          this.canEmpty[c] = 1;
          break;
        }
      }
    }
    for (let c = 0; c <= L; c++) this.fillMark[c] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j]!;
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        this.fillMark[s]!++;
        this.fillMark[e]!--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += this.fillMark[c]!;
      const canFill = run > 0;
      const canEmp = this.canEmpty[c] === 1;
      if (!canFill && !canEmp) return false;
      out[c] = canFill && canEmp ? UNKNOWN : canFill ? FILLED : EMPTY;
    }
    return true;
  }

  // Propagate to a fixed point. Grid is modified in place.
  // With initRow/initCol given, only those two lines start dirty (a trial
  // that changed one cell); otherwise every line starts dirty.
  propagate(grid: Int8Array, initRow = -1, initCol = -1): Status {
    const { W, H } = this;
    const rowDirty = new Uint8Array(H);
    const colDirty = new Uint8Array(W);
    if (initRow < 0) {
      rowDirty.fill(1);
      colDirty.fill(1);
    } else {
      rowDirty[initRow] = 1;
      colDirty[initCol] = 1;
    }
    for (;;) {
      let changed = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          this.rowBuf[x] = grid[y * W + x]!;
          if (this.rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (this.work >= this.limit) return 'stuck';
        if (!this.solveLine(this.rowBuf, this.rows[y]!, this.rowOut)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x]) {
            grid[y * W + x] = this.rowOut[x]!;
            colDirty[x] = 1;
            changed = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          this.colBuf[y] = grid[y * W + x]!;
          if (this.colBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (this.work >= this.limit) return 'stuck';
        if (!this.solveLine(this.colBuf, this.cols[x]!, this.colOut)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y]) {
            grid[y * W + x] = this.colOut[y]!;
            rowDirty[y] = 1;
            changed = true;
          }
        }
      }
      if (!changed) break;
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  verify(grid: Int8Array): boolean {
    const { W, H } = this;
    const clueOf = (cells: number[]): number[] => {
      const out: number[] = [];
      let run = 0;
      for (const c of cells) {
        if (c === FILLED) run++;
        else if (run > 0) {
          out.push(run);
          run = 0;
        }
      }
      if (run > 0) out.push(run);
      return out;
    };
    const same = (a: number[], b: number[]): boolean => a.length === b.length && a.every((v, i) => v === b[i]);
    for (let y = 0; y < H; y++) {
      const row: number[] = [];
      for (let x = 0; x < W; x++) row.push(grid[y * W + x]!);
      if (!same(clueOf(row), this.rows[y]!)) return false;
    }
    for (let x = 0; x < W; x++) {
      const col: number[] = [];
      for (let y = 0; y < H; y++) col.push(grid[y * W + x]!);
      if (!same(clueOf(col), this.cols[x]!)) return false;
    }
    return true;
  }

  // Number of placements of one line consistent with known cells, capped at cap+1.
  countPlacements(line: Int8Array, clue: number[], cap: number): number {
    const L = line.length;
    const k = clue.length;
    const W1 = L + 1;
    const cnt = this.cnt;
    const emptyPref = this.emptyPref;
    const filledPref = this.filledPref;
    for (let i = 0; i < L; i++) {
      emptyPref[i + 1] = emptyPref[i]! + (line[i] === EMPTY ? 1 : 0);
      filledPref[i + 1] = filledPref[i]! + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a: number, b: number): boolean => emptyPref[b]! - emptyPref[a]! === 0;
    const noFilled = (a: number, b: number): boolean => filledPref[b]! - filledPref[a]! === 0;
    for (let i = 0; i <= L; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1]!;
      for (let i = 0; i <= L; i++) cnt[j * W1 + i] = 0;
      for (let i = 1; i <= L; i++) {
        let n = 0;
        if (cnt[j * W1 + i - 1] > 0 && line[i - 1] !== FILLED) n += cnt[j * W1 + i - 1]!;
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) n += cnt[s]!;
          else if (s >= 1 && line[s - 1] !== FILLED) n += cnt[(j - 1) * W1 + s - 1]!;
        }
        cnt[j * W1 + i] = Math.min(cap + 1, n);
      }
    }
    return cnt[k * W1 + L]!;
  }

  // Enumerate placements of a line (cap), each as a full line of FILLED/EMPTY.
  enumeratePlacements(line: Int8Array, clue: number[], cap: number): Int8Array[] {
    const L = line.length;
    const out: Int8Array[] = [];
    const cur = new Int8Array(L).fill(EMPTY);
    const rec = (j: number, pos: number): void => {
      if (out.length >= cap) return;
      if (j === clue.length) {
        for (let c = pos; c < L; c++) if (line[c] === FILLED) return;
        out.push(cur.slice());
        return;
      }
      const len = clue[j]!;
      // Remaining blocks need at least this much room.
      let minRest = 0;
      for (let t = j + 1; t < clue.length; t++) minRest += clue[t]! + 1;
      for (let s = pos; s + len + minRest <= L; s++) {
        // Gap [pos, s) must contain no FILLED (it becomes EMPTY).
        let bad = false;
        for (let c = pos; c < s; c++) if (line[c] === FILLED) {
          bad = true;
          break;
        }
        if (bad) break;
        // Block [s, s+len) must contain no EMPTY.
        for (let c = s; c < s + len; c++) if (line[c] === EMPTY) {
          bad = true;
          break;
        }
        if (bad) continue;
        // Separator after the block must not be FILLED.
        if (s + len < L && line[s + len] === FILLED && j === clue.length - 1) {
          // Last block ending here would leave a FILLED cell after it: invalid.
          // (Still allowed to try later starts.)
        }
        for (let c = s; c < s + len; c++) cur[c] = FILLED;
        const next = s + len + 1;
        // If this is the last block, cells after it must hold no FILLED.
        if (j === clue.length - 1) {
          let ok = true;
          for (let c = s + len; c < L; c++) if (line[c] === FILLED) ok = false;
          if (ok) rec(j + 1, L);
        } else {
          if (s + len < L && line[s + len] === FILLED) {
            // separator cell is FILLED, cannot be the gap: skip this start
          } else {
            rec(j + 1, next);
          }
        }
        for (let c = s; c < s + len; c++) cur[c] = EMPTY;
        if (out.length >= cap) return;
      }
    };
    if (clue.length === 0) {
      for (let c = 0; c < L; c++) if (line[c] === FILLED) return out;
      out.push(new Int8Array(L).fill(EMPTY));
      return out;
    }
    rec(0, 0);
    return out;
  }

  // Pick the line with the fewest placements (>1), scanning all lines.
  // Returns null on contradiction.
  chooseLine(grid: Int8Array): { isRow: boolean; index: number; count: number } | null {
    const { W, H } = this;
    let best: { isRow: boolean; index: number; count: number } | null = null;
    const line = new Int8Array(Math.max(W, H));
    for (let y = 0; y < H; y++) {
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        line[x] = grid[y * W + x]!;
        if (line[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      const n = this.countPlacements(line.subarray(0, W), this.rows[y]!, 33);
      if (n === 0) return null;
      if (n > 1 && (!best || n < best.count)) best = { isRow: true, index: y, count: n };
    }
    for (let x = 0; x < W; x++) {
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        line[y] = grid[y * W + x]!;
        if (line[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      const n = this.countPlacements(line.subarray(0, H), this.cols[x]!, 33);
      if (n === 0) return null;
      if (n > 1 && (!best || n < best.count)) best = { isRow: false, index: x, count: n };
    }
    return best;
  }

  // One trial: set cell, propagate from its row/column only.
  trial(grid: Int8Array, cell: number, value: number): { grid: Int8Array; status: Status } {
    const g = grid.slice();
    g[cell] = value;
    const status = this.propagate(g, Math.floor(cell / this.W), cell % this.W);
    return { grid: g, status };
  }

  // Probing at the root: try every unknown cell both ways; a value that
  // contradicts is ruled out, cells both trials agree on are set. Runs
  // until a full pass moves nothing. Bounded by the work limit.
  probe(grid: Int8Array): Status {
    let status = this.propagate(grid);
    if (status !== 'stuck') return status;
    for (let moved = true; moved;) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.work >= this.limit) return 'stuck';
        const a = this.trial(grid, cell, FILLED);
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        const b = this.trial(grid, cell, EMPTY);
        if (b.status === 'solved') {
          grid.set(b.grid);
          return 'solved';
        }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          moved = true;
        } else if (b.status === 'contradiction') {
          grid.set(a.grid);
          moved = true;
        }
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i]!;
            changed = true;
          }
        }
        if (changed) {
          const s = this.propagate(grid);
          if (s !== 'stuck') return s;
          moved = true;
        }
        if (this.work >= this.limit) return 'stuck';
      }
    }
    return 'stuck';
  }

  dfs(grid: Int8Array, depth: number): Int8Array | null {
    if (this.work >= this.limit || depth > 400) return null;
    const status = this.propagate(grid);
    if (status === 'solved') return grid;
    if (status === 'contradiction') return null;
    const choice = this.chooseLine(grid);
    if (!choice) return null;
    const { W, H } = this;
    if (choice.count <= 24) {
      const line = new Int8Array(choice.isRow ? W : H);
      const clue = choice.isRow ? this.rows[choice.index]! : this.cols[choice.index]!;
      if (choice.isRow) for (let x = 0; x < W; x++) line[x] = grid[choice.index * W + x]!;
      else for (let y = 0; y < H; y++) line[y] = grid[y * W + choice.index]!;
      const placements = this.enumeratePlacements(line, clue, 24);
      if (placements.length === 0) return null;
      for (const pl of placements) {
        const g = grid.slice();
        if (choice.isRow) {
          for (let x = 0; x < W; x++) g[choice.index * W + x] = pl[x]!;
        } else {
          for (let y = 0; y < H; y++) g[y * W + choice.index] = pl[y]!;
        }
        const r = this.dfs(g, depth + 1);
        if (r) return r;
        if (this.work >= this.limit) return null;
      }
      return null;
    }
    // Single-cell branch on the first unknown cell of the chosen line.
    let cell = -1;
    if (choice.isRow) {
      for (let x = 0; x < W; x++) if (grid[choice.index * W + x] === UNKNOWN) {
        cell = choice.index * W + x;
        break;
      }
    } else {
      for (let y = 0; y < H; y++) if (grid[y * W + choice.index] === UNKNOWN) {
        cell = y * W + choice.index;
        break;
      }
    }
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const r = this.dfs(g, depth + 1);
      if (r) return r;
      if (this.work >= this.limit) return null;
    }
    return null;
  }

  solve(): Int8Array {
    const grid = new Int8Array(this.W * this.H);
    if (this.W * this.H <= 2500) {
      const ps = this.probe(grid);
      if (ps === 'solved') return grid;
      if (ps === 'contradiction') {
        // Should not happen (a solution exists); fall through to search.
      }
    }
    const found = this.dfs(grid, 0);
    if (found) return found;
    // Fallback: propagation only, unknowns as EMPTY (valid format, may score 0).
    const g2 = new Int8Array(this.W * this.H);
    this.propagate(g2);
    for (let i = 0; i < g2.length; i++) if (g2[i] === UNKNOWN) g2[i] = EMPTY;
    return g2;
  }
}

function gridText(p: Puzzle, grid: Int8Array): string {
  const rows: string[] = [];
  for (let y = 0; y < p.height; y++) {
    let s = '';
    for (let x = 0; x < p.width; x++) s += grid[y * p.width + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
// Smallest first: they are cheapest to settle, and a timeout later in the
// run still leaves their answers written. Order is fixed, not by clock.
const jobs = ids.map((id) => {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  return { id, puzzle: p, area: p.width * p.height };
});
jobs.sort((a, b) => a.area - b.area || (a.id < b.id ? -1 : 1));
for (const { id, puzzle } of jobs) {
  const area = puzzle.width * puzzle.height;
  const limit = area <= 700 ? 60000 : area <= 2500 ? 100000 : 150000;
  const solver = new Solver(puzzle, limit);
  const grid = solver.solve();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
