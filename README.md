# Witness-Assisted BLS12-381 Groth16 Garbled-Circuit Verifier (`[C5]`)

Standalone, reproducible, formally verified witness-assisted BLS12-381 Groth16 boolean-circuit verifier achieving **567.2M AND gates (8.45 GiB PFHG @ 16 B/AND)** with full G1 + G2 subgroup soundness — and **522.4M AND gates (7.79 GiB PFHG)** in the explicitly documented Tate-kernel variant — with **zero Fiat-Shamir heuristics**, strictly `{XOR, AND}` compatible with `g16gen` / `v5a` / `v5c` / `ckt-gobble`, and backed by a **75-theorem**, zero-`sorry`, zero-`native_decide`, constructive Lean 4 soundness proof suite (`Toolkit.AxiomAudit`).

## Headline Comparison (Real SP1 BLS12-381 Proof Circuit)

| Implementation | Mode | AND Gates | PFHG GiB (16 B/AND) | Emitted Gates | Speedup vs Baseline | vs PR 2B | vs PR `#183` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Upstream `alpenlabs/g16` (`4619788`) | Pure drop-in | 6,540,326,361 | 97.46 GiB (104.65 GB) | 27,553,164,541 | 1.00× | 0.46× | 0.28× |
| Our PRs `#176` (`78b1d52`) + `#177` (`c7e8271`) + 2B (`5523a2d`) | Pure drop-in | 3,030,363,987 | 45.16 GiB (48.49 GB) | 11,702,652,160 | 2.16× | 1.00× | 0.61× |
| Competing draft PR `alpenlabs/g16#183` | Pure drop-in | ~1,839,000,000 | ~27.40 GiB (29.42 GB) | ~6,625,000,000 | 3.56× | 1.65× | 1.00× |
| **This repo — Layer 1 (`bls12-381-sp1`)** | Pure drop-in | 2,442,664,340 | 36.40 GiB (39.08 GB) | 9,234,937,446 | 2.68× | 1.24× | 0.75× |
| **This repo — M3+M4 (`bls12-381-sp1-witness`)** | Witness-assisted (15,420 B) | 645,531,965 | 9.62 GiB (10.33 GB) | 2,594,729,194 | 10.13× | 4.69× | 2.85× |
| **This repo — Push-Down Full sound (`bls12-381-sp1-witness`)** | Witness-assisted (18,325 B) | **567,172,591** | **8.45 GiB (9.07 GB)** | **2,566,728,254** | **11.53×** | **5.34×** | **3.24×** |
| **This repo — Push-Down Tate-kernel (`bls12-381-sp1-witness-tate`)** | Witness-assisted (11,562 B) | **522,448,491** | **7.79 GiB (8.36 GB)** | **2,400,044,302** | **12.52×** | **5.80×** | **3.52×** |

> All numbers are measured by `g16gen measure` (`--exact` for all witness targets and micro-gadgets; `--counts-only` for `bls12-381-sp1`) on `odd-popcount/m.proof`. Iteration history is in [`STATE.md`](STATE.md); rejected ideas are logged in [`DEAD_ENDS.md`](DEAD_ENDS.md).

## Architecture Overview

The verifier splits cleanly into two layers inside an isolated clone of `alpenlabs/g16` (`integration/bls12-381 @ 4619788`, branch `witness-opt` inside `g16/`):

### Layer 1 — Pure Drop-In Field & Bigint Foundation
1. **Free-XOR selectors, 4-AND `2×2`, recursive Karatsuba & Toom-5 `mul` (`bigint/mul.rs`, `bigint/bitheap.rs`):**
   - 1-AND Free-XOR `selector`, `full_adder`, `add_masked_constant_without_carry`, 4-AND exact `2×2` mul, 1-AND `2×2` square, BitHeap 3:2 CSA naive mul/square, and shared `div_2k_minus_1_exact`.
   - Palindromic Power-of-2 Toom-5 (`{0, ∞, ±1, ±2, ±1/2, +4}`) enabled for `mul` (`TOOM5_MUL_THRESHOLD = 300`, `TOOM5_SQ_THRESHOLD = 9999`), dropping `fq-mul` to **`99,572` ANDs** (`-188` ANDs, `-5,841` XORs, `-65` scratch vs Toom-4).
2. **Factored Causal `3p`-Montgomery Reduction (`bls12_381/fq/montgomery.rs`):**
   - Exploits BLS12-381's sparse polynomial:
     $$3p = x^6 - 2x^5 + 2x^3 + x + 1 = u^6 + 2u^5 - 2u^3 - u + 1, \quad u = -x = 2^{16} u_0$$
   - Exploits the exact 4-add factorization:
     $$u_0 = 0\text{xd20100000001} = 1 + 2^{32} + 2^{41}(2^3 - 1)(2^4 - 1)$$
   - Evaluates $Z = T + Q - A - 2C + 2E + F$ causally LSB-to-MSB, reducing $S = Z \gg 381 \in [0, 4p)$ to $[0, p)$ in two conditional subtractions (`16,900` ANDs, `1,538` scratch).
3. **Exact-`Z` `Fq12` (`fq12/exact_z.rs`) & 11-Point Pure-Power-of-2 Exact-`Z` `Fq6` (`fq12/exact_z_fq6.rs`):**
   - `W = 823` (exact minimum), 2-AND/bit `225 = 1 - 2^5 + 2^8` divider, single-BitHeap `mul_3_pow_22_mod2n`, `mul_montgomery_l13` (skipping `b[1] = b[7] = 0` identically), `PreparedFq12Eval` / `mul_by_prepared` (reusing `ne_c` evaluation across all 5 Miller-loop folds), and `mul_scaled_l1_by_l3` (only 3 `Fq2::mul_unreduced` = 6 `3p`-Monts, `s0 = 0` identically).
   - `Fq12::mul_montgomery`: **`2,905,616` ANDs**; `Fq12::square_montgomery`: **`2,018,713` ANDs**.
   - New `exact_z_fq6.rs`: 11 pure-power-of-2 points `[(1,1), (2,1), (1,2), (4,1), (1,4)]` (`W6 = 779`), zero `mul3`/`mul9` during evaluation, fused signed `fq6_mul_sub_montgomery` (`a*b - d*e` in ONE 11-pt interp + 6 `3p`-Monts), and `mul_fq12_by_torus_w` reusing `PreparedFq6Eval`.

### Layer 2 — Witness-Assisted Verifier (`s^2 * a.x = ±1` + 2-Pairing Miller Loop + Torus `T_2(Fq6)`)
1. **Novakovic–Eagen Pairing Proof (`ePrint 2024/640`) with $\lambda = p^7 + x$ (unit cofactor $d' = 1$, zero $w_i$):**
   - Let $E = (p^{12} - 1)/r$. Explicit Bézout certificate `K_NE * (p^7 + x) - T_NE * E = 1` (verified in Lean 4 `Params.lean`) yields a unit residue coset — zero `w_i` witness bits required.
   - Folding `c` directly into the 63-step Miller loop and checking `c` canonical `< p`, `c != 0`, and `f_ac_scaled * c^|x| == conj(Frob_1(c)) * (t_final + w)` collapses `final_exponentiation` (`~1.07B` ANDs) to `~18M` ANDs.
2. **Decoupled Fixed-Base `G_T` Exponentiation on Algebraic Torus `T_2(Fq6)` (`witness/gt_table.rs`):**
   - Because `ark_bls12_381::Bls12_381::final_exponentiation` raises to `3 * E`, using `THREE_E_INV_R = (3 * E)^(-1) mod r` (`Params.lean::three_e_inv_r_spec`) pulls `e(alpha, beta)` and `e(L, gamma)` completely out of the Miller loop into `μ_r`:
     - `T_ab = conj(e(alpha, beta))^(THREE_E_INV_R)`
     - `G_bias = conj(e(k[0], gamma))^(THREE_E_INV_R)`
     - `G_base = conj(e(k[1], gamma))^(THREE_E_INV_R)`
   - Symmetric signed `w = 17` windowing (`W0 = 15` unsigned + `14 × 17` signed = `253` bits, zero carries) + `B = 10` Four-Russians XOR lookup (`0` ANDs for all lookups!) on torus representatives `t(g0 + g1*w) = g0 / g1 ∈ Fq6` (half the bit width!).
   - Each of the 14 steps checks canonical `< p`, `t_acc + pt != 0`, and `fq6_mul_sub_montgomery(t_next, t_acc + pt, t_acc, pt) == v` (**`31,021,000` ANDs total** for the entire `L` MSM + `e(L, gamma)` pairing!).
   - Checks `t_final != t(T_ab)` to reject `L == O` cleanly.
3. **`s^2 * a.x = ±1` Curve Scaling & 2-Pairing Miller Loop (`L_1 * L_3'`):**
   - Since `p ≡ 3 (mod 4)` (`Params.lean::bls_p_mod_4`), for every `a.x != 0`, exactly one of `+a.x^(-1)` or `-a.x^(-1)` is a square `s^2`. Checking `s^2 * a.x == (neg_s ? -1 : +1)` soundly proves `a.x != 0` and `s != 0` (`AffineChord.lean::sqrt_inv_scaling_nonzero`) and eliminates **all 68** variable `a0` muls!
   - Since `h_1` is odd (`Params.lean::bls_h1_odd`), `#E(Fp)` is odd (zero 2-torsion points!), so `c.y != 0` ALWAYS on finite curve points, making `c.y * c_y_inv == 1` 100% complete.
   - `L3ScaledTables` (4 `w = 10` tables: `c_y_inv`, `c.x*c_y_inv`, `gamma_a*c_y_inv`, `gamma_a*c.x*c_y_inv`) + lazy 8-Mont `g2_double/add_witnessed_with_x2_unred` + `mul_scaled_l1_by_l3` + `mul_montgomery_l13` + fused `ψ(B) == -T` subgroup check drops `bls12-381-witness-miller-ne` from `591.36M` down to **`490,293,890` ANDs (`-101.07M` ANDs!)**, `peak_scratch_slots = 2.95M`, and `max_fanout = 823`!
4. **Modular Witness Layout (`bls12_381/witness/`):**
   - `witness.rs`: affine types, canonical `< p` & on-curve checks, `check_fq_inverse`, `demux_one_hot`, shared gate helpers.
   - `witness/curve_ops.rs`: witnessed affine G1/G2 doubling & addition and CM $\mathbb{Z}[\omega]$ `G1` subgroup check (`P == [1 - x] Q`; lazy 3-Mont `g1_double_witnessed` drops `bls12-381-witness-g1-subgroup` from `23.31M` down to **`22,362,049` ANDs** per point, `-1.89M` ANDs across `A` and `C`).
   - `witness/miller.rs`: curve-scaled (`s^2 * a.x = ±1`) 2-pairing Miller loop taking `MillerLoopInputs` with factored `fold_scaled_line`.
   - `witness/const_table.rs`: signed `w = 10` odd-multiple tables and `L3ScaledRow` evaluator.
   - `witness/gt_table.rs`: fixed-base `G_T` exponentiation on the algebraic torus `T_2(Fq6)`.

## Threat Model & Variant Disclosure

- **Soundness Model:** The evaluator is **completely untrusted**. Every hint wire is strictly range-checked (`< p`) and algebraically verified inside the boolean circuit (zero Fiat-Shamir heuristics). Passing `c = 0`, wrong `c` (including non-`r`-th residue scaling `c * ω`), wrong `s`/`neg_s`/`c_y_inv`, tampered `gt_torus_steps`, tampered chord slopes (including forced `dx = 0`, `y = 0`, `P == Q`, `P == -Q`, or infinity inputs), off-curve witnesses, or non-subgroup points always outputs `false`.
- **Default (`bls12-381-sp1-witness`, `check_g1_subgroup = true`):** 100% sound Groth16 verification with full G1 and G2 subgroup checks.
- **Documented Variant (`bls12-381-sp1-witness-tate`, `check_g1_subgroup = false`):** Omits the G1 subgroup checks on `A` and `C`. Because `gcd(h_1, r) = 1` and `B` is subgroup-checked in `G_2`, the Tate pairing kills `h_1`-torsion on valid proofs (`e(A + T, B) = e(A, B)`). **Tradeoff:** This allows **order-3 cofactor malleability** (`(A + (0, 2), B, C)` is accepted!). Demonstrated directly by `tate_variant_cofactor_malleability_demonstration` in `g16/g16ckt/tests/witness_bls12_381.rs` and formally proved in Lean 4 (`SubgroupSoundness.lean`).

## Hint Schema (SP1 BLS12-381 Envelope)

All field elements are canonical little-endian Montgomery residues ($R = 2^{381} \bmod p$), 381 bits per `Fq`, 762 bits per `Fq2`, 2,286 bits per `Fq6`, 4,572 bits per `Fq12`.

| Field | Count | Width (bits) | Full Sound Bits | Tate Variant Bits |
| :--- | ---: | ---: | ---: | ---: |
| `raw_public_input` (36 B, LSB-first/byte) | 1 | 288 | 288 | 288 |
| Uncompressed affine `(A, B, C)` + `is_inf` flags | `8 Fq + 3` | 3,051 | 3,051 | 3,051 |
| Novakovic–Eagen `c ∈ Fq12*` | `12 Fq` | 4,572 | 4,572 | 4,572 |
| Curve scaling `s`, sign `neg_s`, `c_y_inv` | `2 Fq + 1` | 763 | 763 | 763 |
| Torus `T_2(Fq6)` step witnesses (`gt_torus_steps[0..14]`) | `14 Fq6` | 32,004 | 32,004 | 32,004 |
| G1 subgroup witnesses `(Q_A, Q_C)` + `2 × 69` slopes | `142 Fq` | 54,102 | 54,102 | 0 |
| Miller loop G2 slopes (`63` dbl + `5` add) | `68 Fq2` | 51,816 | 51,816 | 51,816 |
| **Total** | | | **146,596 bits (18,325 B)** | **92,494 bits (11,562 B)** |

## Measured Circuit Sizes & Exact `v5a` / Runner Limits

| Target | Primary Inputs | AND Gates | XOR Gates | Emitted Gates | PFHG GiB | `peak_scratch_slots` | `max_fanout` | Fits `v5a` & Runner |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `bls12-381-fq-mont-reduce` | 762 | 16,900 | 63,001 | 79,901 | — | 1,538 | 381 | `true` |
| `bls12-381-fq-mul` | 762 | 99,572 | 267,289 | 366,861 | — | 3,542 | 381 | `true` |
| `bls12-381-fq-square` | 381 | 66,759 | 193,692 | 260,451 | — | 2,929 | 381 | `true` |
| `bls12-381-fq12-mul` | 9,144 | 2,905,616 | 8,716,478 | 11,622,094 | — | 54,958 | 823 | `true` |
| `bls12-381-fq12-square` | 4,572 | 2,018,713 | 6,582,311 | 8,601,024 | — | 46,630 | 405 | `true` |
| `bls12-381-witness-g1-subgroup` | 27,815 | 22,362,049 | 60,979,926 | 83,341,975 | — | 198,927 | 382 | `true` |
| `bls12-381-witness-gt-exp` | 32,259 | 31,021,000 | 393,501,569 | 424,522,569 | 0.46 | 5,490,180 | 32,768 | `true` |
| `bls12-381-witness-miller-ne` | 62,488 | 490,293,890 | 1,480,962,331 | 1,971,256,221 | 7.31 | 2,951,766 | 823 | `true` |
| **`bls12-381-sp1-witness` (full sound)** | **146,596** | **567,172,591** | **1,999,555,663** | **2,566,728,254** | **8.45** | **8,836,927** | **32,768** | **`true`** |
| **`bls12-381-sp1-witness-tate` (Tate-kernel)** | **92,494** | **522,448,491** | **1,877,595,811** | **2,400,044,302** | **7.79** | **8,446,733** | **32,768** | **`true`** |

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
  - Adversarial rejections (`false` under `check_g1_subgroup = true`): flipped public-input bit, swapped `m.proof` on `n.values`, negated `A`, non-subgroup `A`/`C`/`B` (including recomputed Miller slopes for `B'`), off-curve `A`/`B`/`C`, proof infinity flags, raw bit-level non-canonical `>= p` injections (`A.x`, `ne_c.c0`, `s`, `c_y_inv`, `gt_torus_steps[0]`, `Q_A.x`, `g2_slopes[0].c0`), zero prepared input `L = O`, `ne_c = 0`, `ne_c + 1`, `ne_c * ω`, `s = 0`, `s + 1`, flipped `neg_s`, `c_y_inv = 0`, `c_y_inv + 1`, tampered `gt_torus_steps[0]` & `[13]`, tampered `Q_A`/`Q_C`/slopes, and forced `dx = 0` / `y = 0` / `P = -Q` / `A = (0, 2)` slope/inverse forgeries.
  - Tradeoff demonstration: `A' = A + (0, 2)` with fresh hints is **accepted** in Tate-kernel mode (`check_g1_subgroup = false`) and **rejected** in full-sound mode (`check_g1_subgroup = true`).
- **Workspace invariants:** `0` retired BN254 symbols, `cargo fmt --check` clean, `cargo clippy --no-deps --workspace --all-targets --all-features -- -D warnings -A clippy::chunks_exact_to_as_chunks` clean (`0` warnings, `0` errors), `ComponentTemplatePool`-uniform (`HeapBit::Wire`).

## Formal Verification (`lean/`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide`, constructive Lean 4 (`v4.33.1`, **75/75 theorems**) enforced by `Toolkit.AxiomAudit.assertConstructiveAxioms` (allowing only `[propext, Quot.sound]`, zero `Classical.choice`):
- `Params.lean`: BLS12-381 `p, r, x, 3p` polynomial, 4-add `u_0` factorization, divisibility, `E_INV_R` / `THREE_E_INV_R` certificates, `p6_sub_1_div_E`, `bls_h1_odd`, `bls_p_mod_4`, and Bézout certificates.
- `Montgomery3p.lean`: Factored causal `3p`-Montgomery congruence, `< 4p` bound, 2-step reduction, causal `Q[k]` identities, witness inversion soundness, 3-square `Fq2`, `Fq[w]/(w^12 - 2w^6 + 2)` exact-`Z` reduction/tower equivalence, `hi_fold_mont_equiv`, and `odd_div_exact_mod2n_unique`.
- `AffineChord.lean`: Chord/tangent slope uniqueness, `dx == 0` forgery prevention, complete affine addition soundness, curve-scaling isomorphism, `sqrt_inv_scaling_nonzero`, and `scaled_l1_l3_product_s0_zero`.
- `SubgroupSoundness.lean`: Uncompressed canonical/on-curve checks, CM $\mathbb{Z}[\omega]$ `[1-x]Q` G1 subgroup soundness & completeness, fused G2 subgroup soundness, and Tate-kernel G1-omission soundness + explicit order-3 cofactor malleability.
- `NovakovicEagen.lean`: General and BLS12-381 `p^7 + x` pairing soundness/completeness, `c != 0` guard necessity, line-rescaling invariance, `gt_decoupling_e_power`, `gt_decoupling_3e_power`, `torus_t2_factor_invariance`, `torus_t2_step_sound`, and `symmetric_signed_window_exact`.
- `AxiomCheck.lean`: Compile-time `assertConstructiveAxioms` gate + `#print axioms`.
