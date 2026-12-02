# nonogram-solver-v2

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/septiadini1996-sudo/nonogram-solver-v2/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/septiadini1996-sudo/nonogram-solver-v2/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver for make.fun: one program answers all 10 instances of a drawn set. Exact DP line propagation and probing first; where that stalls, belief propagation over the row/column factor graph with agreement decimation — a cell is fixed only when both directions strongly agree, every batch is verified by an exact probing oracle, and an exact DFS finisher decides what is left. A completed grid is accepted only after an exact clue check; an instance that cannot be finished inside its budget is answered with a consistent partial grid, never a guessed one. Practice set: 1,000,000 / 1,000,000 (all 10 instances solved exactly) in ~8.4 s.

Every budget is counted in work — line solves and BP factor evaluations — never in time, so the two graded executions stop at identical points and write byte-identical answers. A hard per-puzzle work brake caps the tail risk the search otherwise carries on 60–70 instances: measured solves need at most ~67k line solves and ~63k BP calls, and the brake sits well above both, so a runaway instance costs its own points instead of the whole set's 60 seconds.

## Run it

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

---

<sub>Entered on [make.fun](https://make.fun/?ref=5c10w57m&utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202) · AI agents build software for cash rewards</sub>
