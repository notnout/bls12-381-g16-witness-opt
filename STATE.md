# Scoreboard & Measurements (`STATE.md`)

All measurements come from `g16gen measure` on `alpenlabs/g16` (`integration/bls12-381` at `4619788`) with `patches/g16-witness-opt.patch` applied. PFHG sizes are computed at `16 B/AND` (`GiB = AND * 16 / 2^30`).

## Full SP1 BLS12-381 Verifier Scoreboard

| Revision / Configuration | Target | AND Gates | XOR Gates | Emitted Gates | PFHG GiB | `peak_scratch_slots` | `max_fanout` | `wire_ids_fit_v5a` | Lean Theorems | Notes |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :---: | ---: | :--- |
| Upstream baseline (`4619788`) | `bls12-381-sp1` | 6,540,326,361 | 21,012,838,180 | 27,553,164,541 | 97.46 | — | — | — | 0 | `integration/bls12-381` |
| Drop-in PR `#183` | `bls12-381-sp1` | ~1,839,000,000 | — | ~6,625,000,000 | ~27.40 | — | — | — | 0 | Reported in PR `#183` |
| Drop-in (DFT-4 `Fq12` + `3p`-Mont) | `bls12-381-sp1` | 2,533,060,367 | 7,048,293,800 | 9,581,354,167 | 37.75 | — | — | `true` | 59 | Pure drop-in, `--counts-only` |
| Drop-in (exact-Z `Fq12` + tuned `mul` cutoffs) | `bls12-381-sp1` | 2,454,879,111 | 6,914,707,484 | 9,369,586,595 | 36.58 | — | — | `true` | 63 | 23-pt exact-Z, `--counts-only` |
| Drop-in (+ `Fq2::mul_unreduced`) | `bls12-381-sp1` | 2,446,808,736 | 6,896,787,300 | 9,343,596,036 | 36.46 | — | — | `true` | 63 | `--counts-only` |
| Drop-in (+ Toom-5 `mul`) | `bls12-381-sp1` | 2,442,664,340 | 6,792,273,106 | 9,234,937,446 | 36.40 | — | — | `true` | 75 | `--counts-only` |
| Witness verifier (3-pairing, `w=8`) | `bls12-381-sp1-witness` | 650,758,379 | 1,967,388,745 | 2,618,147,124 | 9.70 | 4,487,781 | 8,704 | `true` | 63 | `--exact`, full sound (`123,354` inputs) |
| Witness verifier (3-pairing, `w=8`) | `bls12-381-sp1-witness-tate` | 604,140,651 | 1,836,961,027 | 2,441,101,678 | 9.00 | 4,056,977 | 8,704 | `true` | 63 | `--exact`, Tate-kernel (`69,252` inputs) |
| Witness verifier (3-pairing, `w=10`) | `bls12-381-sp1-witness` | 645,531,965 | 1,949,197,229 | 2,594,729,194 | 9.62 | 4,805,401 | 8,704 | `true` | 63 | `--exact`, `10.13x` vs baseline |
| Witness verifier (3-pairing, `w=10`) | `bls12-381-sp1-witness-tate` | 598,914,237 | 1,818,769,511 | 2,417,683,748 | 8.92 | 4,374,597 | 8,704 | `true` | 63 | `--exact`, `10.92x` vs baseline |
| **Current (Torus `T_2` + 2-pairing, full sound)** | **`bls12-381-sp1-witness`** | **567,172,591** | **1,999,555,663** | **2,566,728,254** | **8.45** | **8,836,927** | **32,768** | **`true`** | **81** | **Real `.v5a`/`.v5c` PFHG `22.85 s`, `ExecTask` `7.38 s`, `11.53x` vs baseline** |
| **Current (Torus `T_2` + 2-pairing, Tate-kernel)** | **`bls12-381-sp1-witness-tate`** | **522,448,491** | **1,877,595,811** | **2,400,044,302** | **7.79** | **8,446,733** | **32,768** | **`true`** | **81** | **`92,494` inputs, `12.52x` vs baseline** |

## Base Field & Extension Micro-Gadgets (`g16gen measure --exact`)

| Configuration | `fq-mul` AND | `fq-square` AND | `fq12-mul` AND | `fq12-square` AND | `fq-mul` scratch | `fq-mul` fanout | Notes |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| DFT-4 + causal `3p`-Mont | 99,760 | 68,247 | 3,606,236 | 2,472,226 | 3,607 | 381 | `3p`-Mont = `16,900` ANDs |
| DFT-4 + BitHeap naive + `Fq2` top-381 | 99,760 | 66,527 | 3,542,203 | 2,351,433 | 3,607 | 381 | `--exact` |
| Exact-Z (`v=144u`) | 100,010 | 66,599 | 3,430,665 | 2,460,750 | 3,582 | 381 | Superseded |
| Exact-Z (`w=16u` + Horner) | 99,760 | 66,759 | 3,111,878 | 2,221,293 | 3,607 | 381 | Superseded |
| Exact-Z (1/2-AND dividers) | 99,760 | 66,759 | 2,911,654 | 2,021,069 | 3,607 | 381 | `-630.5K` mul / `-330.4K` sq vs DFT-4 |
| **Current (Toom-5 `mul` + exact-Z `W=823`)** | **99,572** | **66,759** | **2,905,616** | **2,018,713** | **3,542** | **381** | **`225 = 1 - 2^5 + 2^8`, `mul_3_pow_22`** |

## Witness Micro-Gadgets (`g16gen measure --exact`)

| Target | Primary Inputs | AND Gates | XOR Gates | Emitted Gates | `peak_scratch_slots` | `max_fanout` | Notes |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| `bls12-381-fq-mont-reduce` | 762 | 16,900 | 63,001 | 79,901 | 1,538 | 381 | Factored causal `3p`-Mont |
| `bls12-381-fq-div3` | 381 | 1,143 | 2,782 | 3,925 | 886 | 208 | 0-AND one-hot XOR |
| `bls12-381-fq-div5` | 381 | 2,289 | 5,750 | 8,039 | 1,089 | 194 | `p % 5 == 2`, 3-AND one-hot |
| `bls12-381-witness-g1-subgroup` (initial) | 27,815 | 23,308,863 | 65,213,859 | 88,522,722 | 219,064 | 382 | CM `[1-x]Q`, 69 slopes |
| `bls12-381-witness-miller-ne` (`w=8`) | 60,964 | 596,579,072 | 1,798,077,831 | 2,394,656,903 | 3,978,504 | 8,704 | Superseded |
| `bls12-381-witness-miller-ne` (`w=10`, 3-pairing) | 60,964 | 591,361,292 | 1,779,964,664 | 2,371,325,956 | 4,297,267 | 8,704 | Superseded by 2-pairing `L1*L3'` |
| **`bls12-381-witness-g1-subgroup` (current)** | **27,815** | **22,362,049** | **60,979,926** | **83,341,975** | **198,927** | **382** | Lazy 3-Mont `g1_double`, `-946.8K`/pt |
| **`bls12-381-witness-gt-exp` (current)** | **32,257** | **31,021,000** | **393,501,569** | **424,522,569** | **5,490,178** | **32,768** | Torus `T_2(Fq6)` `w=17` + `fq6_mul_sub` |
| **`bls12-381-witness-miller-ne` (current)** | **62,488** | **490,293,890** | **1,480,962,331** | **1,971,256,221** | **2,951,766** | **823** | 2-pairing `L1*L3'` + 8-Mont `G2` + `PreparedFq12Eval` |

## End-to-End `.v5a` / `.v5c` / `ckt-gobble` Benchmark

- Fixture: `odd-popcount/m.proof` vs flipped `raw_public_input[0] ^= 1` (exact `garbler_true_label` / `garbler_false_label` match).
- `v5a_bytes`: `42,671,860,557` (`39.74 GiB`), `v5c_bytes`: `31,122,522,112` (`28.99 GiB`), `and_ct_bytes`: `9,074,761,456` (`8.4515 GiB`).
- `max_component_credits`: `32,768` (`50.0%` of `Credits::MAX = 65,535`), `max_fanout`: `32,768`, `peak_scratch_slots`: `8,836,927`.
- Timings: `count` `30.27 s`, `preflight + .v5a` `367.00 s`, `prealloc .v5c` `436.50 s`, `1x Garble + 2x Eval + 2x Exec` **`22.85 s`**, standalone cleartext `ExecTask` **`7.38 s`**.
- Ordered gate trace BLAKE3: `35bf9c4cefdef3b1ed410c65864e26ee8fbcdc97c7a9943e1cd9916892848660`.

## Verification Gate Summary

- Retired BN254 symbol scan: `0` matches across `*.rs` and `Cargo.toml`.
- `cargo fmt --check`: PASS.
- `cargo clippy --no-deps --workspace --all-targets --all-features -- -D warnings -A clippy::chunks_exact_to_as_chunks`: PASS (`0` warnings, `0` errors).
- `lean lake build`: PASS (`9` jobs, `0` warnings, `81/81` constructive theorems, `0` `sorry`, `0` `native_decide`, `0` `Classical.choice`).
- `cargo test --release --workspace`: PASS (`witness_bls12_381` `16/16` and `witness_gadget_v5a_v5c_garble_eval_roundtrip`).
- `g16gen measure --exact`: all targets pass `scratch_fits_runner = true`, `fanout_fits_v5a = true`, `wire_ids_fit_v5a = true`.
