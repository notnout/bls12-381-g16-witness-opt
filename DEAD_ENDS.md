# Rejected Ideas & Dead Ends (`DEAD_ENDS.md`)

Mathematically disproved or empirically rejected approaches recorded with exact measurements.

## Mathematical Dead Ends

### 1. Naive Novakovic–Eagen Exponent `lambda = p - x`
- **Idea:** Use `r | (p - x)` (`Frob_1(c) == f * c^|x|`).
- **Why rejected:** `m = (p - x) / r = (x - 1)^2 / 3` shares a large cofactor with `E = (p^12 - 1) / r`:
  `gcd(m, E) = 1 - x = 15,132,376,222,941,642,753 = 3 * 11 * 10177 * 859267 * 52437899`, which would require a large residue witness `w_i`.
- **Replacement:** `lambda = p^7 + x = p^7 - |x| > 0`, which satisfies `gcd(p^7 + x, p^12 - 1) = r` and `gcd(p^7 + x, E) = 1` (unit cofactor, zero `w_i` bits).

### 2. Pure 23-Point `Fq[w]` Evaluation + Newton Interpolation in `Fq`
- **Idea:** Evaluate degree-11 polynomials over `Fq[w] / (w^12 - 2w^6 + 2)` at `{0, inf, ±1, ..., ±10, 11}`.
- **Why rejected:** Analytic model predicted `~403K` ANDs for prime divisions + `~395K` ANDs for Newton-to-monomial conversion, giving `~3.42M` ANDs/mul and `~2.48M` ANDs/square (worse than 11-point DFT-4 at `3.54M` / `2.35M` with 3-square `Fq2::square`).
- **Replacement:** Later superseded by rational exact-Z nodes `w = 16u` (pure shift unscaling) with 1/2-AND causal dividers (see #7).

### 3. 2-Mul `Fq2::square` via `(a + b)(a - b), 2ab`
- **Why rejected in boolean circuits:** `mul(381)` costs `~84,919` ANDs while `square(381)` costs `~50,172` ANDs, so `3 * square` (`150,516` ANDs) beats `2 * mul` (`169,838` ANDs) by `19,322` ANDs per `Fq2::square`.

### 4. Unfactored `u_0` in Causal `3p`-Montgomery Reduction
- **Measured:** Streaming `u_0 = 0xd20100000001` as 6 raw shifts cost `~18,356` core + `~1,140` final (`~19,496` ANDs).
- **Replacement:** Factored `u_0 = 1 + 2^32 + 2^41 * (2^3 - 1) * (2^4 - 1)` with fused `F` and 1-carry `Q[k]` drops total reduction cost to `16,900` ANDs.

### 5. Attempting a `< 63`-bit G1 Subgroup Witness via `[(1 - x)/3] Q`
- **Why rejected:** Tested on 10 random torsion points `Q in E(Fp)[h_1]`: `1 - x` killed 10/10, while `(1 - x)/3` killed only 4/10 because `(0, 2)` has order 3. Thus `1 - x` is the minimal exponent killing `E(Fp)[h_1]`.

## Empirical Experiments

### 6. Aggressive Lower Toom-3 Cutoffs (`TOOM3_MUL_THRESHOLD = 64` / `96`)
- **Measured:** With BitHeap naive mul/sq, `len = 64` mul gave `karatsuba = 5,277` vs `toom3 = 5,540`. Setting `TOOM3_MUL_THRESHOLD = 96, TOOM4_MUL_THRESHOLD = 112` raised `fq-mul` from `99,760` to `100,010`. Setting `TOOM3_SQ_THRESHOLD = 96, TOOM4_SQ_THRESHOLD = 180` raised `fq-square` from `66,527` to `66,599` and regressed `karatsuba_square_policy`.
- **Kept:** `TOOM3_MUL_THRESHOLD = 90`, `TOOM4_MUL_THRESHOLD = 112`, `TOOM3_SQ_THRESHOLD = 114`, `TOOM4_SQ_THRESHOLD = 180`.

### 7. Exact-Z `Fq[w]` Initial Node Choice (`v = 144u`)
- **Measured:** `fq12-mul` = `3,430,665` ANDs, `fq12-square` = `2,460,750` ANDs (worse than DFT-4 `2,351,433`) due to repeated `144^k = 2^(4k) * 9^k` divisions.
- **Replacement:** Rational nodes `w = 16u` (pure shift unscaling), Horner 3-points, cached `c0 * 3^22`, and direct 1/2-AND causal dividers dropped `fq12-mul` to `2,911,654` ANDs and `fq12-square` to `2,021,069` ANDs (`2,905,616` / `2,018,713` with Toom-5 `mul` and `W = 823`).

### 8. Lim–Lee Comb / Frobenius-GLV for `G1` MSM Scalar Check
- `sp1_msm_witnessed` already costs only `6.41M` ANDs (~1% of the verifier) with `w = 11` Free-XOR lookup and 23 slopes, so extra GLV complexity has negligible ROI.

### 9. Further Lazy Reduction on `(q0, q2, q_prod)` in `mul_line_l1_by_l23`
- `q0`, `q2`, and `q_prod` are independent `Fq2::mul_montgomery` outputs whose 6 `3p`-Montgomery reductions cannot be dropped without moving the `Fq12::mul_montgomery` input bound outside `[0, p)`. Combining `p0, p3, vp1, vm1` lazily already captured the full `-2` reductions/row win (`14 -> 12`).

### 10. `w = 8` vs `w = 10` (and Beyond) Odd-Multiple Tables
- `w = 8` (`128` entries) left the full-sound verifier at `650,758,379` ANDs. Moving to `w = 10` (`512` entries) reduced total ANDs by `-5.23M` (`645,531,965`) with modest scratch growth (`4.49M -> 4.81M`). Pushing to `w = 11` gives diminishing NAF-digit savings against table build cost and scratch footprint.

### 11. Single-Heap `BitHeap::mod2n(2 * len)` Karatsuba Combine
- **Measured:** `+895` ANDs worse on `fq-mul` (`99,760 -> 100,655`), `+1,258` ANDs worse on `fq-square` (`66,759 -> 68,017`), and broke `karatsuba_square_policy` at `len = 21` (`426` vs `420`). Reverted.

### 12. Toom-5 for `square` (`TOOM5_SQ_THRESHOLD = 300`)
- **Measured:** Toom-5 improved `mul` (`fq-mul`: `99,760 -> 99,572`, `-188` ANDs, `-5,841` XORs, `-65` scratch), but regressed `square` (`fq-square`: `66,759 -> 67,191`, `+432` ANDs; `fq12-square`: `2,021,069 -> 2,023,756`). Kept `TOOM5_MUL_THRESHOLD = 300` and disabled `TOOM5_SQ_THRESHOLD = 9999`.

### 13. Pure RNS-NTT `Fq12::mul` & Witnessed `(C, Q)` over RNS
- **Modeled:** Best pure RNS-NTT (`b = 48`, `17` primes) cost `3.13M` mul / `2.18M` sq (worse than exact-Z `2.91M` / `2.02M`) due to input reduction (`350K * 2`) and CRT reconstruction (`745K`). Witnessing `(C, Q)` over RNS cost `3.34M` and added `175 KB` of witness bits.

### 14. 3-Way `f * L1 * L23` Single-Shot Evaluation
- **Why rejected:** Degree `11 + 8 + 11 = 30` requires `2 * 31 = 62` pointwise products (`> 21 + 23 = 44`), strictly worse than staging `L1 * L3'` before `f * L13`.

### 15. Permuting `WS` Interpolation Nodes in `exact_z.rs`
- **Why rejected:** Exhaustive search over all `720` permutations confirmed the existing order is already globally optimal (`59/75/95` ANDs/bit).
