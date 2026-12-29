# Scoreboard & Iteration State (`STATE.md`)

All measurements come from `g16gen measure` on the isolated `g16/` clone (branch `witness-opt`, base `4619788`), with PFHG calculated at `16 B/AND` (`GiB = AND * 16 / 2^30`).

## Full SP1 BLS12-381 Verifier Scoreboard

| Iteration / Commit | Target | AND Gates | XOR Gates | Emitted Gates | PFHG GiB | `peak_scratch_slots` | `max_fanout` | `wire_ids_fit_v5a` | Lean Theorems | Notes |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :---: | ---: | :--- |
| Baseline (`4619788`) | `bls12-381-sp1` | 6,540,326,361 | 21,012,838,180 | 27,553,164,541 | 97.46 | — | — | — | 0 | Upstream `integration/bls12-381` |
| Our PRs `#176+#177+2B` (`5523a2d`) | `bls12-381-sp1` | 3,030,363,987 | 8,672,288,173 | 11,702,652,160 | 45.15 | — | — | — | 0 | Prior pure drop-in best (local) |
| Competing PR `#183` | `bls12-381-sp1` | ~1,839,000,000 | — | ~6,625,000,000 | ~27.40 | — | — | — | 0 | Reported in PR #183 description |
| M0 (Scaffold) | — | — | — | — | — | — | — | — | 59 | Workspace, docs, harness, Lean suite (0 sorry, constructive) |
| M1 (DFT-4 `Fq12` + `3p`-Mont) | `bls12-381-sp1` | 2,533,060,367 | 7,048,293,800 | 9,581,354,167 | 37.75 | — | — | true | 59 | Pure drop-in, `--counts-only` |
| M1+M2 (`exact_z` v3 + `mul` cutoffs) | `bls12-381-sp1` | 2,454,879,111 | 6,914,707,484 | 9,369,586,595 | 36.58 | — | — | true | 63 | Pure drop-in, `--counts-only`, 23-pt palindromic exact-`Z` |

## Micro-Gadget Scoreboard (`g16gen measure --exact`)

| Iteration | `fq-mul` AND | `fq-square` AND | `fq12-mul` AND | `fq12-square` AND | `fq-mul` scratch | `fq-mul` fanout | Notes |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| PR `#176` (`78b1d52`) | 137,487 | 98,443 | — | — | 6,253 | 381 | Karatsuba + classic Mont |
| PR `#177` (`c7e8271`) | 116,965 | 84,666 | — | — | 15,048 | 381 | Toom-4 + BitHeap + classic Mont |
| PR 2B (`5523a2d`) | 111,843 | 79,544 | — | — | 8,462 | 381 | Toom-4 + Fermat-CRT Mont |
| M1 (DFT-4) | 99,760 | 68,247 | 3,606,236 | 2,472,226 | 3,607 | 381 | Causal `3p`-Mont (`16,900` ANDs), `--counts-only` for `fq12` |
| M1 (DFT-4 + BitHeap naive + `Fq2` top-381) | 99,760 | 66,527 | 3,542,203 | 2,351,433 | 3,607 | 381 | `--exact` clean (`d5` XOR copy) |
| M1+M2 (`exact_z` v1, `v=144u`) | 100,010 | 66,599 | 3,430,665 | 2,460,750 | 3,582 | 381 | Superseded by v2/v3 |
| M1+M2 (`exact_z` v2, `w=16u` + Horner) | 99,760 | 66,759 | 3,111,878 | 2,221,293 | 3,607 | 381 | Superseded by v3 |
| M1+M2 (`exact_z` v3, 1/2-AND dividers) | 99,760 | 66,759 | **2,911,654** | **2,021,069** | 3,607 | 381 | **`-630.5K` mul / `-330.4K` sq vs DFT-4** |

## Witness Micro-Gadgets (`g16gen measure --exact`)

| Target | AND Gates | XOR Gates | Emitted Gates | `peak_scratch_slots` | `max_fanout` | Notes |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `bls12-381-fq-mont-reduce` | 16,900 | 63,001 | 79,901 | 1,538 | 381 | Factored causal `3p`-Mont |
| `bls12-381-fq-div3` | 1,143 | 2,782 | 3,925 | 886 | 208 | 0-AND one-hot XOR |
| `bls12-381-fq-div5` | 2,289 | 5,750 | 8,039 | 1,089 | 194 | `p % 5 == 2`, 3-AND one-hot |
| `bls12-381-witness-g1-subgroup` | 23,308,863 | 65,213,859 | 88,522,722 | 219,064 | 382 | CM `[1-x]Q`, 69 slopes |
| `bls12-381-witness-msm` | 6,418,546 | 35,665,656 | 42,084,202 | 65,354 | 767 | Free-XOR `w=11`, 23 slopes |
