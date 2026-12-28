# Scoreboard & Iteration State (`STATE.md`)

All measurements come from `g16gen measure` on the isolated `g16/` clone (branch `witness-opt`, base `4619788`), with PFHG calculated at `16 B/AND` (`GiB = AND * 16 / 2^30`).

## Full SP1 BLS12-381 Verifier Scoreboard

| Iteration / Commit | Target | AND Gates | XOR Gates | Emitted Gates | PFHG GiB | `peak_scratch_slots` | `max_fanout` | `wire_ids_fit_v5a` | Lean Theorems | Notes |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :---: | ---: | :--- |
| Baseline (`4619788`) | `bls12-381-sp1` | 6,540,326,361 | 21,012,838,180 | 27,553,164,541 | 97.46 | — | — | — | 0 | Upstream `integration/bls12-381` |
| Our PRs `#176+#177+2B` (`5523a2d`) | `bls12-381-sp1` | 3,030,363,987 | 8,672,288,173 | 11,702,652,160 | 45.15 | — | — | — | 0 | Prior pure drop-in best (local) |
| Competing PR `#183` | `bls12-381-sp1` | ~1,839,000,000 | — | ~6,625,000,000 | ~27.40 | — | — | — | 0 | Reported in PR #183 description |
| M0 (Scaffold) | — | — | — | — | — | — | — | — | _TBD_ | Workspace, docs, harness, Lean `Params.lean` |

## Micro-Gadget Scoreboard (`g16gen measure --exact`)

| Iteration | `fq-mul` AND | `fq-square` AND | `fq12-mul` AND | `fq12-square` AND | `fq-mul` scratch | `fq-mul` fanout | Notes |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| PR `#176` (`78b1d52`) | 137,487 | 98,443 | — | — | 6,253 | 381 | Karatsuba + classic Mont |
| PR `#177` (`c7e8271`) | 116,965 | 84,666 | — | — | 15,048 | 381 | Toom-4 + BitHeap + classic Mont |
| PR 2B (`5523a2d`) | 111,843 | 79,544 | — | — | 8,462 | 381 | Toom-4 + Fermat-CRT Mont |
| M1 | _TBD_ | _TBD_ | _TBD_ | _TBD_ | _TBD_ | _TBD_ | Factored causal `3p`-Mont + 2-lvl Toom + DFT-4 `Fq12` |
