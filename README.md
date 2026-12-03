# Nonogram solver

Entry for make.fun `nonogram-solver-01-run-20261202`. Single file, Node 22,
no dependencies, no network, no clock.

## How it works

- Each line (row or column) is solved exactly with a forward/backward
  dynamic program over its block placements: a cell is set only when every
  placement consistent with the known cells agrees on it, and a line with
  no consistent placement is a contradiction.
- Lines are propagated to a fixed point, dirty lines only.
- Probing (medium puzzles): every unknown cell is tried both ways; a value
  that contradicts is ruled out, and cells both trials agree on are set.
  This is what cracks puzzles that line solving alone cannot finish.
- Search: depth-first, branching on the line with the fewest placements —
  whole placements when there are at most 24, otherwise a single cell
  (filled first). All work is budgeted by line-solve count, never by wall
  clock, and every choice order is fixed, so two runs write identical bytes.
- If the budget runs out, the propagated grid is written with unknowns as
  empty, so every instance is always answered in the stated format.

## Run

```sh
MAKEFUN_INPUT_DIR=<input> MAKEFUN_OUTPUT_DIR=<output> node main.ts
```

Practice set (kit): 6/10 solved, score 600,000, about 19 s locally.
