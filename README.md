# Witness-Assisted BLS12-381 Groth16 Garbled-Circuit Verifier (`[C5]`)

Standalone, reproducible, formally verified witness-assisted BLS12-381 Groth16 boolean-circuit verifier achieving **645.5M AND gates (9.62 GiB PFHG @ 16 B/AND)** with full G1 + G2 subgroup soundness — and **598.9M AND gates (8.92 GiB PFHG)** in the explicitly documented Tate-kernel variant — strictly `{XOR, AND}` compatible with `g16gen` / `v5a` / `v5c` / `ckt-gobble`, and backed by a **63-theorem**, zero-`sorry`, zero-`native_decide`, constructive Lean 4 soundness proof suite (`Toolkit.AxiomAudit`).

## Headline Comparison (Real SP1 BLS12-381 Proof Circuit)

| Implementation | Mode | AND Gates | PFHG GiB (16 B/AND) | Emitted Gates | Speedup vs Baseline | vs PR 2B | vs PR `#183` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Upstream `alpenlabs/g16` (`4619788`) | Pure drop-in | 6,540,326,361 | 97.46 GiB (104.65 GB) | 27,553,164,541 | 1.00× | 0.46× | 0.28× |
| Our PRs `#176` (`78b1d52`) + `#177` (`c7e8271`) + 2B (`5523a2d`) | Pure drop-in | 3,030,363,987 | 45.16 GiB (48.49 GB) | 11,702,652,160 | 2.16× | 1.00× | 0.61× |
| Competing draft PR `alpenlabs/g16#183` | Pure drop-in | ~1,839,000,000 | ~27.40 GiB (29.42 GB) | ~6,625,000,000 | 3.56× | 1.65× | 1.00× |
| **This repo — Layer 1 (`bls12-381-sp1`)** | Pure drop-in | 2,446,808,736 | 36.46 GiB (39.15 GB) | 9,343,596,036 | 2.67× | 1.24× | 0.75× |
| **This repo — Full sound (`bls12-381-sp1-witness`)** | Witness-assisted (15,420 B) | **645,531,965** | **9.62 GiB (10.33 GB)** | **2,594,729,194** | **10.13×** | **4.69×** | **2.85×** |
| **This repo — Tate-kernel (`bls12-381-sp1-witness-tate`)** | Witness-assisted (8,657 B) | **598,914,237** | **8.92 GiB (9.58 GB)** | **2,417,683,748** | **10.92×** | **5.06×** | **3.07×** |

> All numbers are measured by `g16gen measure` (`--exact` for all witness targets and micro-gadgets; `--counts-only` for `bls12-381-sp1`) on `odd-popcount/m.proof`. Iteration history is in [`STATE.md`](STATE.md); rejected ideas are logged in [`DEAD_ENDS.md`](DEAD_ENDS.md).

## Architecture Overview

The verifier splits cleanly into two layers inside an isolated clone of `alpenlabs/g16` (`integration/bls12-381 @ 4619788`, branch `witness-opt` inside `g16/`):

### Layer 1 — Pure Drop-In Field & Bigint Foundation
1. **Free-XOR selectors & 2-level Toom-Cook (`bigint/mul.rs`, `bigint/bitheap.rs`, `bigint/add.rs`):**
   - 1-AND Free-XOR `selector`, `full_adder`, `add_masked_constant_without_carry`, 4-AND `2×2` mul, 1-AND `2×2` square, and BitHeap 3:2 CSA naive mul/square.
   - Tuned cutoffs: `is_use_karatsuba = (len == 14 || len >= 16)`, `TOOM3_MUL_THRESHOLD = 90`, `TOOM4_MUL_THRESHOLD = 112`, `is_use_karatsuba_sq = (len >= 20)`, `TOOM3_SQ_THRESHOLD = 114`, `TOOM4_SQ_THRESHOLD = 180` (`33/33` `bigint::mul::` unit tests pass).
2. **Factored Causal `3p`-Montgomery Reduction (`bls12_381/fq/montgomery.rs`):**
   - Exploits BLS12-381's sparse polynomial:
     $$3p = x^6 - 2x^5 + 2x^3 + x + 1 = u^6 + 2u^5 - 2u^3 - u + 1, \quad u = -x = 2^{16} u_0$$
   - Exploits the exact 4-add factorization:
     $$u_0 = 0\text{xd20100000001} = 1 + 2^{32} + 2^{41}(2^3 - 1)(2^4 - 1)$$
   - Evaluates $Z = T + Q - A - 2C + 2E + F$ causally LSB-to-MSB, reducing $S = Z \gg 381 \in [0, 4p)$ to $[0, p)$ in two conditional subtractions (`16,900` ANDs, `1,538` scratch).
3. **Unreduced 382-bit `Fq2` (`fq2.rs`) & Palindromic 23-Point Exact-`Z` `Fq12` (`fq12/exact_z.rs`):**
   - `Fq2::mul_unreduced` and `Fq2::square_montgomery` use unreduced 382-bit `(a0 + a1)` sums, non-borrowing 763-bit cross-term subtraction, and top-381/382-bit conditional reduction mod `p * R`.
   - `Fq12::mul_montgomery` (`2,911,654` ANDs) and `Fq12::square_montgomery` (`2,021,069` ANDs) evaluate over `Fq[w] / (w^12 - 2w^6 + 2)` at 23 palindromic rational nodes (`w = 16u`, pure right-shift unscaling), Horner 3-points, cached `c0*3^22`/`c22*3^22`, fused tower reduction, and direct 1-AND/bit (`2^k ± 1`) / 2-AND/bit (`1 + 2^{k1} + 2^{k2}`) causal dividers — beating 11-pt DFT-4 by **-630.5K ANDs/mul** and **-330.4K ANDs/sq**.
   - `Fq12::mul_line_l1_by_l23` combines `p0, p3, vp1, vm1` lazily in `[0, p * R)` before Montgomery reduction (**12** `3p`-Mont reductions per row instead of 14).

### Layer 2 — Witness-Assisted Verifier
1. **Novakovic–Eagen Pairing Proof (`ePrint 2024/640`) with $\lambda = p^7 + x$ (unit cofactor $d' = 1$, zero $w_i$):**
   - Let $E = (p^{12} - 1)/r$. Because $\gcd(p^7 + x, p^{12} - 1) = r$ and $\gcd(p^7 + x, E) = 1$, the explicit Bézout certificate `K_NE * (p^7 + x) - T_NE * E = 1` (verified in Lean 4 `Params.lean`) yields a unit residue coset — **zero** `w_i` witness bits required.
   - Folding `c` directly into the 63-step Miller loop and checking `c` canonical `< p`, `c != 0`, and `f_pos_scaled * c^|x| == conj(Frob_1(c)) * T_pos` collapses `final_exponentiation` (`~1.07B` ANDs) to `~18M` ANDs.
2. **Uncompressed Affine Proof Inputs `(A, B, C)`:**
   - Direct canonical `< p` range checks, explicit infinity flags, and on-curve checks ($y^2 = x^3 + 4$ on $E(\mathbb{F}_p)$ and $y^2 = x^3 + 4(1+u)$ on $E'(\mathbb{F}_{p^2})$), eliminating in-circuit square-root decompression.
3. **CM $\mathbb{Z}[\omega]$ Witness-Checked G1 Subgroup Check (`A = [1 - x] Q_A`, `C = [1 - x] Q_C`):**
   - Verifying $P = [1 - x]Q$ with canonical, finite, on-curve $Q$ proves $P \in G_1$ unconditionally (`23,308,863` ANDs per point, 69 slopes). Enabled by default (`WitnessVerifyConfig { check_g1_subgroup: true }`).
4. **Curve-Scaled Affine Miller Loop + Fused G2 Subgroup + `w = 10` Pre-Multiplied `L_23` Lines:**
   - Verifies `a.x * a_x_inv == 1` and `a.y * a_y_inv == 1`, scales $s = -A_x \cdot a_{y,\text{inv}}$, $\alpha = A_y^2 \cdot a_{x,\text{inv}}^3$, $\tilde{B} = (s^2 B_x, s^3 B_y)$.
   - Squaring-accelerated `g2_double_witnessed_with_x2` and `g2_add_distinct_witnessed_with_x2` carry `t_x2` / reuse `b_tilde_x2`, replacing `lam * u` with `((lam + u)^2 - lam^2 - u^2) / 2`.
   - Every G2 doubling enforces `T.y != 0 && 2*T.y*lam == 3*T.x^2`; every G2 add enforces `T.x != B_tilde.x && (T.x - B_tilde.x)*lam == T.y - B_tilde.y`.
   - Fuses the G2 subgroup check via $\tilde{T} = (s^2 \psi_x(B), -s^3 \psi_y(B))$.
   - Precomputed `w = 10` signed odd-multiple tables (`512` entries, width `391`) evaluate `L_23 = L_2(L) * L_3(C)` (`s0 = 0` identically) using fused 2-term `BitHeap::mod2n(763)` + top-382 `Fq::reduce_sum` -> only **8** `3p`-Mont reductions per row.
5. **Free-XOR Affine-Table G1 MSM (`w = 11`):**
   - One-hot demux + Four-Russians XOR table lookup (`0` ANDs for lookup!) with 22 witnessed distinct-or-infinity additions + 1 complete `bias` addition (`6,418,546` ANDs).

## Threat Model & Variant Disclosure

- **Soundness Model:** The evaluator is **completely untrusted**. Every hint wire is strictly range-checked (`< p`) and algebraically verified inside the boolean circuit. Passing `c = 0`, wrong `c` (including non-`r`-th residue scaling `c * ω`), wrong inverses, tampered chord slopes (including forced `dx = 0`, `y = 0`, `P == Q`, `P == -Q`, or infinity inputs), off-curve witnesses, or non-subgroup points always outputs `false`.
- **Default (`bls12-381-sp1-witness`, `check_g1_subgroup = true`):** 100% sound Groth16 verification with full G1 and G2 subgroup checks.
- **Documented Variant (`bls12-381-sp1-witness-tate`, `check_g1_subgroup = false`):** Omits the G1 subgroup checks on `A` and `C`. Because `gcd(h_1, r) = 1` and `B` is subgroup-checked in `G_2`, the Tate pairing kills `h_1`-torsion on valid proofs (`e(A + T, B) = e(A, B)`). **Tradeoff:** This allows **order-3 cofactor malleability** (`(A + (0, 2), B, C)` is accepted!). Demonstrated directly by `tate_variant_cofactor_malleability_demonstration` in `g16/g16ckt/tests/witness_bls12_381.rs` and formally proved in Lean 4 (`SubgroupSoundness.lean`).

## Hint Schema (SP1 BLS12-381 Envelope)

All field elements are canonical little-endian Montgomery residues ($R = 2^{381} \bmod p$), 381 bits per `Fq`, 762 bits per `Fq2`, 4,572 bits per `Fq12`.

| Field | Count | Width (bits) | Full Sound Bits | Tate Variant Bits |
| :--- | ---: | ---: | ---: | ---: |
| `raw_public_input` (36 B, LSB-first/byte) | 1 | 288 | 288 | 288 |
| Uncompressed affine `(A, B, C)` + `is_inf` flags | `8 Fq + 3` | 3,051 | 3,051 | 3,051 |
| Novakovic–Eagen `c ∈ Fq12*` | `12 Fq` | 4,572 | 4,572 | 4,572 |
| Inversion hints `(a_x_inv, a_y_inv)` | `2 Fq` | 762 | 762 | 762 |
| G1 subgroup witnesses `(Q_A, Q_C)` + `2 × 69` slopes | `142 Fq` | 54,102 | 54,102 | 0 |
| Miller loop G2 slopes (`63` dbl + `5` add) | `68 Fq2` | 51,816 | 51,816 | 51,816 |
| G1 MSM affine slopes (`22` win + `1` bias) | `23 Fq` | 8,763 | 8,763 | 8,763 |
| **Total** | | | **123,354 bits (15,420 B)** | **69,252 bits (8,657 B)** |

## Measured Circuit Sizes & Exact `v5a` / Runner Limits

| Target | Primary Inputs | AND Gates | XOR Gates | Emitted Gates | PFHG GiB | `peak_scratch_slots` | `max_fanout` | Fits `v5a` & Runner |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `bls12-381-fq-mont-reduce` | 762 | 16,900 | 63,001 | 79,901 | — | 1,538 | 381 | `true` |
| `bls12-381-fq-mul` | 762 | 99,760 | 273,130 | 372,890 | — | 3,607 | 381 | `true` |
| `bls12-381-fq-square` | 381 | 66,759 | 193,692 | 260,451 | — | 2,929 | 381 | `true` |
| `bls12-381-fq12-mul` | 9,144 | 2,911,654 | 8,853,043 | 11,764,697 | — | 58,503 | 828 | `true` |
| `bls12-381-fq12-square` | 4,572 | 2,021,069 | 6,586,275 | 8,607,344 | — | 46,715 | 405 | `true` |
| `bls12-381-witness-g1-subgroup` | 27,815 | 23,308,863 | 65,213,859 | 88,522,722 | — | 219,064 | 382 | `true` |
| `bls12-381-witness-msm` | 9,018 | 6,418,546 | 35,665,656 | 42,084,202 | — | 65,354 | 767 | `true` |
| `bls12-381-witness-miller-ne` | 60,964 | 591,361,292 | 1,779,964,664 | 2,371,325,956 | 8.81 | 4,297,267 | 8,704 | `true` |
| **`bls12-381-sp1-witness` (full sound)** | **123,354** | **645,531,965** | **1,949,197,229** | **2,594,729,194** | **9.62** | **4,805,401** | **8,704** | **`true`** |
| **`bls12-381-sp1-witness-tate` (Tate-kernel)** | **69,252** | **598,914,237** | **1,818,769,511** | **2,417,683,748** | **8.92** | **4,374,597** | **8,704** | **`true`** |

## Reproduction Commands

```sh
# Full verification gate (retired symbols, fmt, clippy -D warnings, Lean 4 AxiomAudit,
# workspace release tests incl. 15/15 witness_bls12_381, micro-gadgets, SP1 counts & exact)
./scripts/loop.sh all

# Individual stages
./scripts/loop.sh check
./scripts/loop.sh test
./scripts/loop.sh micro
./scripts/loop.sh sp1

# Direct Lean 4 build & axiom audit
cd lean && lake build
```

## Verification & Adversarial Test Suite

- **End-to-end SP1 & Adversarial Tests (`g16/g16ckt/tests/witness_bls12_381.rs`, `15/15` passing):**
  - Positive real SP1 proofs: `odd-popcount/m.proof` and `n.proof` (full sound) and `m.proof` (Tate-kernel).
  - Adversarial rejections (`false` under `check_g1_subgroup = true`): flipped public-input bit, swapped `m.proof` on `n.values`, negated `A`, non-subgroup `A`/`C`/`B` (including recomputed Miller slopes for `B'`), off-curve `A`/`B`/`C`, proof infinity flags, raw bit-level non-canonical `>= p` injections into proof & hints (`A.x`, `ne_c.c0`, `Q_A.x`, `g2_slopes[0].c0`, `msm_slopes[0]`), zero prepared input `L = O`, `ne_c = 0`, `ne_c + 1`, `ne_c * ω` (non-`r`-th residue), wrong `a_x_inv`/`a_y_inv`, tampered `Q_A`/`Q_C`/slopes, and forced `dx = 0` / `y = 0` / `P = -Q` / `A = (0, 2)` slope/inverse forgeries.
  - Tradeoff demonstration: `A' = A + (0, 2)` with fresh hints is **accepted** in Tate-kernel mode (`check_g1_subgroup = false`) and **rejected** in full-sound mode (`check_g1_subgroup = true`).
- **Workspace invariants:** `0` retired BN254 symbols, `cargo fmt --check` clean, `cargo clippy --no-deps --workspace --all-targets --all-features -- -D warnings -A clippy::chunks_exact_to_as_chunks` clean (`0` warnings, `0` errors), `ComponentTemplatePool`-uniform (`HeapBit::Wire`).

## Formal Verification (`lean/`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide`, constructive Lean 4 (`v4.33.1`, **63/63 theorems**) enforced by `Toolkit.AxiomAudit.assertConstructiveAxioms` (allowing only `[propext, Quot.sound]`, zero `Classical.choice`):
- `Params.lean`: BLS12-381 `p, r, x, 3p` polynomial, 4-add `u_0` factorization, divisibility, and Bézout certificates.
- `Montgomery3p.lean`: Factored causal `3p`-Montgomery congruence, `< 4p` bound, 2-step reduction, causal `Q[k]` identities, witness inversion soundness, 3-square `Fq2`, `Fq[w]/(w^12 - 2w^6 + 2)` exact-`Z` reduction/tower equivalence, `hi_fold_mont_equiv`, and `odd_div_exact_mod2n_unique`.
- `AffineChord.lean`: Chord/tangent slope uniqueness, `dx == 0` forgery prevention, complete affine addition soundness, and curve-scaling isomorphism.
- `SubgroupSoundness.lean`: Uncompressed canonical/on-curve checks, CM $\mathbb{Z}[\omega]$ `[1-x]Q` G1 subgroup soundness & completeness, fused G2 subgroup soundness, and Tate-kernel G1-omission soundness + explicit order-3 cofactor malleability.
- `NovakovicEagen.lean`: General and BLS12-381 `p^7 + x` pairing soundness/completeness, `c != 0` guard necessity, and line-rescaling invariance.
- `AxiomCheck.lean`: Compile-time `assertConstructiveAxioms` gate + `#print axioms`.
