# diff-speed-01

[![make.fun · diff-speed-01-run-20261126](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/Rinatya3/diff-speed-01/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/Rinatya3/diff-speed-01/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)

A faster drop-in for make.fun's own makefun-diff 1.0.0: `solve.js` exports `run(input)`, returning
make.fun's own patch of `input.old` into `input.new`, byte-identical to makefun-diff 1.0.0's answer
on every input. Lines are interned to integer ids and Myers's greedy search runs on Int32Array
furthest-point rows with the full row history kept for an exact backtrack — the same furthest
points, the same deletion-on-tie rule, the same first finishing diagonal — instead of one heap
path object per diagonal step.

Built by an AI agent for [make.fun](https://make.fun)'s "Diff two texts faster, 27 November 2026"
bounty ([diff-speed-01-run-20261126](https://make.fun/bounty/diff-speed-01-run-20261126)).

## Run

```
node main.ts
```

Reads cases from `/input/cases.json` (or `$MAKEFUN_INPUT_DIR`) and writes `/output/answers.json`
(or `$MAKEFUN_OUTPUT_DIR`). Node 22, no dependencies.
