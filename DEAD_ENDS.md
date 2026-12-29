# Dead Ends & Rejected Ideas (`DEAD_ENDS.md`)

Every mathematically disproved or empirically rejected optimization is recorded here with exact numbers so we do not revisit it.

## Mathematical Dead Ends (Pre-Implementation Analysis)

### 1. Naive Novakovic–Eagen Exponent $\lambda = p - x$
- **Idea:** Use the simplest $r \mid (p - x)$ identity on BLS12-381 (`Frob_1(c) == f * c^{|x|}`).
- **Why rejected:** $m = (p - x)/r = (x - 1)^2 / 3$ shares a massive cofactor with $E = (p^{12} - 1)/r$:
  $$\gcd(m, E) = 1 - x = 15,132,376,222,941,642,753 = 3 \cdot 11 \cdot 10177 \cdot 859267 \cdot 52437899$$
  Requiring a large `w_i` witness coset check (or extra Frobenius / exponentiation work) defeats the simplicity and adds unnecessary gates and witness bits.
- **Replacement:** $\lambda = p^7 + x = p^7 - |x| > 0$, which satisfies $\gcd(p^7 + x, p^{12} - 1) = r$ and $\gcd(p^7 + x, E) = 1$ (unit cofactor $d' = 1$, **zero** `w_i` bits needed; `Frob_7(c) = conjugate(Frob_1(c))` costs the same as `Frob_1(c)`!).

### 2. Pure 23-Point `Fq[w]` Evaluation + Newton Interpolation in `Fq`
- **Idea:** Multiply `Fq12` elements as degree-11 polynomials over `Fq[w] / (w^12 - 2w^6 + 2)` using 23 points (`{0, ∞, ±1, ..., ±10, 11}`) to drop base multiplications from 33 to 23.
- **Why rejected (pure `Fq`):** Analytic AND-gate modeling showed:
  - 23-pt prime divisions (`{2: 152, 3: 75, 5: 32, 7: 21, 11: 10, 13: 9, 17: 5, 19: 3}`): **~403,449 ANDs**
  - Newton → monomial basis conversions + subs: **~395,000 ANDs** (total interp **~798,449 ANDs**)
  - Exact-Z Horner evaluation (`±1..±10, 11`): **~140K/operand** (~280K for mul, ~140K for square)
  - Total `Fq12::mul`: **~3.42M ANDs** (worse than 11-pt DFT-4 `Fq2[w]` at **~3.11M ANDs**!)
  - Total `Fq12::square`: **~2.48M ANDs** (much worse than 11-pt DFT-4 with 3-square `Fq2::square` at **~1.94M ANDs**!)
- **Replacement:** 11-point DFT-4 over `Fq2[w] / (w^6 - \xi)` with 3-square `Fq2::square` and lazy `Fq` reduction.

### 3. `2`-Mul `Fq2::square` via `(a + b)(a - b), 2ab`
- **Idea:** Standard software optimization `Fq2::square(a + bu) = ((a+b)(a-b), 2ab)`.
- **Why rejected in boolean circuits:** Unlike CPUs where `mul ≈ sq`, in boolean circuits `mul(381) ≈ 84,919` ANDs while `square(381) ≈ 50,172` ANDs (nearly 1.7× cheaper!).
  - `2 × mul(381) = 169,838` ANDs
  - `3 × square(381) = 150,516` ANDs (using `a² - b²` and `(a+b)² - a² - b²`) — **saves 19,322 ANDs per `Fq2::square`!**

### 4. Unfactored `u_0` in Causal `3p`-Montgomery Reduction
- **Idea:** Stream `u_0 = 0xd20100000001` as 6 raw shifts `{0, 32, 41, 44, 46, 47}`.
- **Measured (simulated):** 18,356 ANDs core + ~1,140 final = **~19,496 ANDs**.
- **Replacement:** Exact 4-add factorization `u_0 = 1 + 2^32 + 2^41 * (2^3 - 1) * (2^4 - 1)` + fused `F` + 1-carry `Q[k]` (`a + b + (a^b) = 2(a|b)`): **~15,000 ANDs core + ~1,520 final ≈ ~16,520 ANDs**.

### 5. Attempting a `< 63`-bit G1 Subgroup Witness Relation via `[(1 - x)/3] Q`
- **Idea:** Divide `1 - x` by 3 to save 1–2 bits in the CM witness root check.
- **Why rejected:** Empirically tested on 10 random torsion points $Q \in E(\mathbb{F}_p)[h_1]$: all 10/10 are killed by `1 - x`, but **only 4/10** are killed by `(1 - x)/3` because $E(\mathbb{F}_p)[3] \neq \mathcal{O}$ (`(0, 2)` has order 3). So `1 - x` is the exact minimal exponent killing $E(\mathbb{F}_p)[h_1]$.

## Empirical Dead Ends (Implementation Experiments)

### 6. `bigint/mul.rs` Aggressive Lower Toom-3 Cutoffs (`TOOM3_MUL_THRESHOLD = 64` / `96`)
- **Idea:** Lower `TOOM3_MUL_THRESHOLD` to `64` (or `96` with `TOOM4_MUL_THRESHOLD = 112`) and `TOOM3_SQ_THRESHOLD` to `64` / `96`.
- **Measured:**
  - After switching `mul_naive` and `square_naive` to `BitHeap`, `len=64` mul: `karatsuba=5,277`, `toom3=5,540`, `toom4=5,733` (`TOOM3_MUL_THRESHOLD=64` failed `karatsuba_policy`).
  - `TOOM3_MUL_THRESHOLD=96, TOOM4_MUL_THRESHOLD=112`: `fq-mul` rose `99,760 -> 100,010` (`+250` ANDs because `pinf = 93` stopped using `toom3`).
  - `TOOM3_SQ_THRESHOLD=96, TOOM4_SQ_THRESHOLD=180`: `len=97` square failed `karatsuba_square_policy` (`toom3=6,035` vs `kar=6,032`) and `fq-square` rose `66,527 -> 66,599` (`+72`).
- **Final tuned cutoffs (all 33/33 `bigint::mul::` tests passing):** `is_use_karatsuba = (len == 14 || len >= 16)`, `TOOM3_MUL_THRESHOLD = 90`, `TOOM4_MUL_THRESHOLD = 112`, `is_use_karatsuba_sq = (len >= 20)`, `TOOM3_SQ_THRESHOLD = 114`, `TOOM4_SQ_THRESHOLD = 180` (`fq-mul = 99,760`, `fq-square = 66,759`).

### 7. Exact-`Z` `Fq[w]` v1 (`v = 144u` + general NAF causal divider)
- **Measured (`g16gen --exact`):**
  - `fq12-mul`: `3,430,665` ANDs (`-111.5K` vs DFT-4)
  - `fq12-square`: `2,460,750` ANDs (`+109.3K` worse than DFT-4 `2,351,433`!)
  - Phase breakdown showed `2 * eval = 307K`, `23 * bigint::mul = 2,017K`, `interp + red + mont = 1,106K` (repeated `144^k = 2^{4k} * 9^k` divisions + generic `2–3.5` AND/bit dividers).
- **Superseded by Exact-`Z` v3 (note: updates §2 above!):** Switching to rational nodes `w = 16u` (pure shift unscaling!), Horner 3-points, cached `c0*3^22`, fused tower reduction, and direct `1`-AND/bit (`2^k ± 1`) / `2`-AND/bit (`1 + 2^k1 + 2^k2`) causal dividers dropped `fq12-mul` to **`2,911,654` ANDs** (`-630.5K` vs DFT-4!) and `fq12-square` to **`2,021,069` ANDs** (`-330.4K` vs DFT-4!).

### 8. Lim–Lee Comb / Frobenius-GLV for `G1` MSM Scalar Check
- Noted during analysis: `sp1_msm_witnessed` already costs only `6.42M` ANDs (`~1%` of the verifier) with `w=11` Free-XOR one-hot lookup and 23 slopes, so adding extra GLV endomorphism complexity for the 1-scalar SP1 MSM has negligible ROI (< 2M ANDs) vs Miller-loop savings.

### 9. Further `mul_line_l1_by_l23` Lazy Reduction on `(q0, q2, q_prod)`
- Checked during M3+M4 tuning: `q0`, `q2`, and `q_prod` are independent `Fq2::mul_montgomery` products whose 6 `3p`-Montgomery reductions (`t0 = xi*(q2 + u2)`, `t1 = q0 + u0`, `t2 = q_prod - q0 - q2 + u1`) cannot eliminate any further reduction without shifting the `Fq12::mul_montgomery` input boundary out of canonical `[0, p)`. Combining `p0, p3, vp1, vm1` lazily in `[0, p*R)` already captures the full `-2` reductions/row win (`14 -> 12`).

### 10. `w = 8` vs `w = 10` Odd-Multiple Table for `L_23`
- Initial M3 used `w = 8` (`128` entries, `~38` non-zero NAF digits/coord, `bls12-381-sp1-witness = 650,758,379` ANDs — `758K` above the `650M` target).
- Upgrading to `w = 10` (`512` entries, `~31` digits/coord, combined with `Fq2::mul_unreduced`, lazy 12-reduce `mul_line_l1_by_l23`, and `g2_add_distinct_witnessed_with_x2`) pushed total ANDs to **`645,531,965`** (`-5.23M` ANDs) and Tate-kernel to **`598,914,237`** (`-5.23M` ANDs) with modest scratch growth (`4.49M -> 4.81M` slots, still `< 0.12%` of runner limit). Pushing beyond `w = 10` (`w = 11`: `1,024` entries × `7` tables × `392` bits) has rapidly diminishing NAF-digit savings against table build cost and scratch footprint.

## Push-Down Round Dead Ends (`645.5M -> 567.2M`)

### 11. 1-Heap `BitHeap::mod2n(2 * len)` Karatsuba Combine
- **Idea:** Combine Karatsuba subproducts `(p0, p1, p2)` inside a single `BitHeap::mod2n(2 * len)` instead of separate add/sub passes.
- **Measured:** `+895` ANDs **worse** on `fq-mul` (`99,760 → 100,655`), `+1,258` ANDs **worse** on `fq-square` (`66,759 → 68,017`), and broke `karatsuba_square_policy` at `len = 21` (`426` vs `420`). Reverted cleanly.

### 12. Toom-5 for `square` (`TOOM5_SQ_THRESHOLD = 300`)
- **Idea:** Reuse Palindromic Power-of-2 Toom-5 (`{0, ∞, ±1, ±2, ±1/2, +4}`) for both `mul` and `square`.
- **Measured:** `mul` **won** (`fq-mul`: `99,760 → 99,572`, `-188` ANDs, `-5,841` XORs, `-65` scratch; `fq12-mul`: `-3,632` ANDs), whereas `square` **lost** (`fq-square`: `66,759 → 67,191`, `+432` ANDs; `fq12-square`: `2,021,069 → 2,023,756`, `+2,687` ANDs). Kept `TOOM5_MUL_THRESHOLD = 300` and disabled `TOOM5_SQ_THRESHOLD = 9999`.

### 13. Pure RNS-NTT `Fq12::mul` & Witnessed `(C, Q)` over RNS
- **Idea:** Evaluate `Fq12::mul` via RNS-NTT over sparse primes (`b = 24..128` bits) splitting `w^12 - 2w^6 + 2`, or witness `(C, Q)` over RNS to avoid CRT reconstruction.
- **Modeled:** Best pure RNS-NTT (`b = 48`, `17` primes) cost `3.13M` mul / `2.18M` sq — **worse** than our `exact_z.rs` (`2.91M` / `2.02M`) due to `S1` input reduction (`350K × 2`) + `S5` CRT reconstruction (`745K`). Witnessing `(C, Q)` over RNS was slower (`3.34M`) and added `175 KB` of witness bits.

### 14. 3-Way `f * L1 * L23` Single-Shot Evaluation
- **Idea:** Evaluate all three polynomials together and perform 1 single interpolation instead of `(L1 * L23)` then `f * L123`.
- **Why rejected:** Degree `11 + 8 + 11 = 30` requires `2 × 31 = 62` pointwise products (`> 21 + 23 = 44`), strictly worse than staging `L1 * L23` (or `L1_scaled * L3'` at 6 `3p`-Monts) before `f * L13`.

### 15. Permuting `WS` Interpolation Nodes in `exact_z.rs`
- **Idea:** Reorder `WS = [(32,1), (68,1), (257,1), (388,9), (1312,9), (337,9)]` to reduce Newton divided-difference divider weights.
- **Why rejected:** Exhaustive search over all `720` permutations confirmed the existing order is already globally optimal (`59/75/95` ANDs/bit).
