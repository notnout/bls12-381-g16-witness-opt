# Witness-Assisted BLS12-381 Groth16 Garbled-Circuit Verifier (`[C5]`)

Standalone, reproducible, formally verified witness-assisted BLS12-381 Groth16 boolean-circuit verifier achieving **567.2M AND gates (8.45 GiB PFHG @ 16 B/AND)** with full G1 + G2 subgroup soundness — and **522.4M AND gates (7.79 GiB PFHG)** in the explicitly documented Tate-kernel variant — with **zero Fiat-Shamir heuristics**, strictly `{XOR, AND}` compatible with `g16gen` / `v5a` / `v5c` / `ckt-gobble` (verified end-to-end on real `.v5a`/`.v5c` artifacts and PFHG garble/eval in **22.85 s**!), and backed by an **81-theorem**, zero-`sorry`, zero-`native_decide`, constructive Lean 4 soundness proof suite (`Toolkit.AxiomAudit`).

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
| `bls12-381-witness-gt-exp` | 32,257 | 31,021,000 | 393,501,569 | 424,522,569 | 0.46 | 5,490,178 | 32,768 | `true` |
| `bls12-381-witness-miller-ne` | 62,488 | 490,293,890 | 1,480,962,331 | 1,971,256,221 | 7.31 | 2,951,766 | 823 | `true` |
| **`bls12-381-sp1-witness` (full sound)** | **146,596** | **567,172,591** | **1,999,555,663** | **2,566,728,254** | **8.45** | **8,836,927** | **32,768** | **`true`** |
| **`bls12-381-sp1-witness-tate` (Tate-kernel)** | **92,494** | **522,448,491** | **1,877,595,811** | **2,400,044,302** | **7.79** | **8,446,733** | **32,768** | **`true`** |

## Reproduction Commands

```sh
# 1. Clone alpenlabs/g16 at 4619788 and apply patches/g16-witness-opt.patch
# 2. Run the full verification gate (retired symbols, fmt, clippy -D warnings, Lean 4 AxiomAudit,
#    workspace release tests incl. 16/16 witness_bls12_381, micro-gadgets, SP1 counts & exact)
./scripts/setup_g16.sh && ./scripts/loop.sh all

# Individual stages (after setup_g16.sh)
./scripts/loop.sh check
./scripts/loop.sh test
./scripts/loop.sh micro
./scripts/loop.sh sp1

# Direct Lean 4 build & axiom audit
cd lean && lake build
```

## End-to-End `.v5a` / `.v5c` / `ckt-gobble` Verification & Benchmark

Measured via `cargo test --release -p g16gen -- sp1_witness_full_v5a_v5c_garble_eval --ignored --nocapture` on the real SP1 fixture `odd-popcount/m.proof` (single-pass `GarbleEvalExecTask` driving `ckt-gobble` PFHG half-gates + two evaluators + two cleartext executors, followed by standalone `ckt-runner-exec::ExecTask`):

| Metric | Measured Value | Limit / Check |
| :--- | ---: | :--- |
| AND gates (`and_ct_bytes`) | `567,172,591` (`9,074,761,456 B` = **8.4515 GiB**) | Exact `16 B/AND` PFHG |
| XOR gates / Emitted gates | `1,999,555,663` / `2,566,728,254` | Exact 0-gate parity |
| Ordered gate trace BLAKE3 | `35bf9c4cefdef3b1…92848660` | Full 64-hex in test log |
| `.v5a` artifact size (`g16.ckt`) | `42,671,860,557 B` (`39.74 GiB`) | Checksum PASS |
| `.v5c` artifact size (`v5c.ckt`) | `31,122,522,112 B` (`28.99 GiB`) | Checksum PASS |
| `peak_scratch_slots` (`header.scratch_space`) | `8,836,927` (`~141 MB`/instance @ 16 B/label) | `0.21%` of `u32::MAX` |
| `max_fanout` | `32,768` | `0.20%` of `v5a_credits` (`16,777,215`) |
| `max_component_credits` | `32,768` | `50.0%` of `Credits::MAX` (`65,535`) |
| Garbled output labels (`m.proof` / `raw[0] ^= 1`) | Exact `garbler_true_label` / `garbler_false_label` | PASS (`true` / `false`) |
| `count` / `preflight + .v5a` / `prealloc .v5c` | `30.27 s` / `367.00 s` / `436.50 s` | Apple Silicon |
| **PFHG `1× Garble + 2× Eval + 2× Exec`** | **`22.85 s`** | Full 2.57B-gate `.v5c` stream |
| **Standalone cleartext `ExecTask`** | **`7.38 s`** | Full 2.57B-gate `.v5c` stream |

## BitVM3 / Mosaic Wire-Cost & Fanout Accounting

Although `primary_inputs` rises from `1,824` (compressed pure drop-in) to `146,596` bits (`18,325 B`), **zero extra bytes hit Bitcoin on-chain**:

| Input Partition | Bits | Bytes | Protocol Binding & Cost |
| :--- | ---: | ---: | :--- |
| Public input (`raw_public_input`) | `288` | `36.0 B` | On-chain committed |
| Uncompressed affine proof `(A, B, C)` + `is_inf` | `3,051` | `381.4 B` | On-chain committed |
| **On-chain committed subtotal** | **`3,339`** | **`417.4 B`** | **`0` extra on-chain bytes for hints** |
| Untrusted evaluator-only advice (`ne_c`, `s`/`neg_s`, `c_y_inv`, `gt_torus_steps`, `G1` subgroup, `G2` slopes) | `143,257` | `17,907.1 B` | OT extension: `143,257 × 16 B ≈ 2.29 MB` one-time setup vs **−19 to −89 GiB** saved in garbled tables (`~8,500×` to `~39,000×` net savings) |

- **Fanout & `component_credits`:** `max_fanout = 32,768` (`0.20%` of `v5a_credits = 16,777,215`) and exact `max_component_credits = 32,768` (`50.0%` of `Credits::MAX = 65,535`, driven by `idx_bits[15]` inside `demux_one_hot(16)` in `eval_gt_rhs_torus` — well below `preflight`'s 80% warning threshold).

## Completeness Edge Cases & Exceptional-Point Analysis

Every completeness assumption in the witness-assisted push-down is either mathematically impossible, enforced at compile time, or bounded with explicit failure semantics (all strictly **completeness-only** — soundness holds unconditionally because the circuit checks every guard):

1. **Torus `T_2(Fq6)` (`gt_table.rs`):**
   - For `g = c0 + c1·w ∈ μ_r`, `g.c1 = 0 ⇔ g = 1` (since `r` is odd, `-1 ∉ μ_r`; proved in `NovakovicEagen.lean::order_two_trivial_in_mu_r`).
   - `signed[j][idx] = H_j^{2·idx+1}` has `1 ≤ 2·idx+1 < 2^17 < r`, so it never hits `1` when `G_base ≠ 1`.
   - `t_ab` and all `32,768` `w0` entries are checked deterministically before emitting gates by `check_key_witness` → `try_get_gt_tables` (random VK hit probability `≤ 2^{-240}`; `0` hits on SP1 VK).
   - At each of the 14 window steps, `t_acc + pt = 0` occurs iff the partial exponent `d_j(s) = -dlog_{G_base}(T_ab · G_bias)` (`≤ 14/r ≈ 2^{-251}` per honest proof). When it happens, `compute_gt_torus_witness` returns `Err(...)` and the circuit's `denom_nz` check outputs `false`.
2. **`s^2 · a.x = ±1` curve scaling (`miller.rs`):**
   - On `E(Fp): y^2 = x^3 + 4`, `x = 0 ⇒ y = ±2` (order 3). Since `gcd(3, r) = 1`, `a.x = 0` is impossible for every `A ∈ G_1 \ {O}` (`SubgroupSoundness.lean::g1_nonzero_not_order3`).
   - Even in Tate-kernel mode, shifting `A ∈ G_1 \ {O}` by any `h_1`-torsion point `T ∈ E(Fp)[h_1]` can never land on `(0, ±2)` because `3 ∣ h_1` and `gcd(h_1, r) = 1` (`SubgroupSoundness.lean::tate_shift_cannot_land_on_order3`). Pure torsion `A = (0, ±2)` is cleanly rejected in both full-sound and Tate-kernel modes.
3. **`c.y = 0` line normalization (`miller.rs`):** Since `h_1` and `r` are both odd (`Params.lean::bls_h1_odd`, `bls_r_odd`), `#E(Fp) = h_1 · r` is odd, so `E(Fp)` has **zero** 2-torsion points (`y = 0`) anywhere — both full-sound and Tate-kernel modes always have `c.y ≠ 0`.
4. **Miller & G1-subgroup intermediate slopes (`miller.rs`, `curve_ops.rs`):** All loop multipliers along `|x|` and `1 - x` satisfy `1 ≤ k < 2^64 << r - 1`, so intermediate points are never `O`, never have `y = 0`, and never hit `dx = 0`.
5. **Scalar width & degenerate inputs:** `digest_wire_sp1` emits `[WireId; 253]` directly (`SCALAR_BITS = 253`), enforcing `scalar < 2^253` at compile time. `A, B, C, L = O` are rejected (matching upstream `groth16_bls12_381.rs`). `check_key_witness` validates finiteness, on-curve, subgroup membership, `ell_coeffs_unit_c2(-delta)`, and `try_get_gt_tables` with **0 emitted gates** on failure.

## Verification & Adversarial Test Suite

- **End-to-end SP1 & Adversarial Tests (`g16/g16ckt/tests/witness_bls12_381.rs`, `16/16` passing):**
  - Positive real SP1 proofs: `odd-popcount/m.proof` and `n.proof` (full sound) and `m.proof` (Tate-kernel).
  - Adversarial rejections (`false` under `check_g1_subgroup = true`): flipped public-input bit, swapped `m.proof` on `n.values`, negated `A`, non-subgroup `A`/`C`/`B` (including recomputed Miller slopes for `B'`), off-curve `A`/`B`/`C`, proof infinity flags, raw bit-level non-canonical `>= p` injections (`A.x`, `ne_c.c0`, `s`, `c_y_inv`, `gt_torus_steps[0]`, `Q_A.x`, `g2_slopes[0].c0`), zero prepared input `L = O`, `ne_c = 0`, `ne_c + 1`, `ne_c * ω`, `s = 0`, `s + 1`, flipped `neg_s`, `c_y_inv = 0`, `c_y_inv + 1`, tampered `gt_torus_steps[0]` & `[13]`, tampered `Q_A`/`Q_C`/slopes, forced `dx = 0` / `y = 0` / `P = -Q` / `A = (0, 2)` slope/inverse forgeries, and `rejects_malformed_verifying_keys_before_emitting_gates` (`alpha/beta/gamma/delta/k[1]=O`, non-subgroup VK points, wrong `gamma_abc_g1.len()` — all `0` emitted gates).
  - Tradeoff demonstration: `A' = A + (0, 2)` with fresh hints is **accepted** in Tate-kernel mode (`check_g1_subgroup = false`) and **rejected** in full-sound mode (`check_g1_subgroup = true`), while pure torsion `A = (0, 2)` is rejected in both.
- **Extreme-value & debug-mode verification:** `exact_z_fq6_extremes_p_minus_1` (fixing `reduce_and_mont_tower_fq6` debug assertion to `2 * 381 + 12`), `extreme_p_minus_1_mul_and_square_match_native` (raw `p - 1` limbs exercising 764-bit `p2`/`s_sum` wrap mod `2^763`), `witnessed_g2_ops_reject_infinity_flags`, `gt_torus_try_compress_and_overrange_guard`, and heap-backed `RawBits` in `curve_ops::tests`.
- **Workspace invariants:** `0` retired BN254 symbols, `cargo fmt --check` clean, `cargo clippy --no-deps --workspace --all-targets --all-features -- -D warnings -A clippy::chunks_exact_to_as_chunks` clean (`0` warnings, `0` errors), `0` `#[allow(...)]` attributes in touched modules, `ComponentTemplatePool`-uniform (`HeapBit::Wire`).

## Formal Verification & Lean-to-Rust Boundary (`lean/`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide`, constructive Lean 4 (`v4.33.1`, **81/81 theorems**, `0` warnings) enforced by `Toolkit.AxiomAudit.assertConstructiveAxioms` (allowing only `[propext, Quot.sound]`, zero `Classical.choice`). All 7 obsolete DFT-4 `GaussInt` proofs were removed so every theorem corresponds directly to active Rust code.

| Layer | Proved Constructively in Lean 4 (81 Theorems) | Verified by Rust Tests / Runtime Checks | Explicit Trusted / Unformalized Boundary |
| :--- | :--- | :--- | :--- |
| Constants & parameters (`Params.lean`) | Bit-exact `BLS_P`, `BLS_R`, `BLS_U`, `BLS_U0`, `BLS_H1`, `K_NE`, `E_INV_R`, `THREE_E_INV_R`, `BLS_ONE_MINUS_X`; `3p` poly; `u0` factorization; `bezout_3_r`, `bezout_m1_r`, `bezout_h1_r`, `bezout_p7_plus_x_E`, `bls_h1_odd`, `bls_r_odd`, `bls_h1_div_3`, `bls_p_mod_4`, `p6_sub_1_div_E` | Automated cross-check matching `K_NE_U64_LE`, `THREE_E_INV_R_U64_LE`, `ONE_MINUS_X` bit-for-bit | `ark_bls12_381` Montgomery encoding & host `generate_sp1_witness` (completeness-only; untrusted by verifier) |
| Arithmetic & `3p`-Mont (`Montgomery3p.lean`) | Congruence, `< 4p` bound, 2-step reduction, causal `Q[k]` rules, `u0` stream mul, witness inversion soundness/uniqueness, Mont bijection, 3-sq `Fq2`, `fq2_im_fits_763`, `fq12_poly_w_*`, `fq6_poly_v_*`, `exact_z_fq12_coeff_bound`, `exact_z_fq6_coeff_bound`, `hi_fold_mont_equiv`, `odd_div_exact_mod2n_unique` | `montgomery.rs`, `fq2.rs` (incl. `p-1` extreme), `exact_z.rs`, `exact_z_fq6.rs` (incl. `p-1` extreme), `const_table.rs` differential tests (debug + release) | Gate-level boolean lowering (`BitHeap`, Toom-4/5, `w=10` w-NAF) & BLAKE3 circuit (`blake3.rs`) |
| Affine chords & scaling (`AffineChord.lean`) | Chord/tangent uniqueness, `dx == 0` / `y == 0` forgery prevention, complete-add slope independence, curve-scaling iso & slope, `sqrt_inv_scaling_nonzero`, `scaled_l1_l3_product_s0_zero` | `curve_ops.rs` (`g1`/`g2` inf, `dx=0`, `y=0`, `P=-Q`), `const_table.rs` `L1*L3'` differential tests | Exact equivalence of Rust `LineFolder` sign convention `sigma_lam` against `ark_bls12_381` (tested end-to-end on `m.proof` / `n.proof`) |
| Subgroup & Tate kernel (`SubgroupSoundness.lean`) | Canonical `< p`, CM `[1-x]Q` G1 soundness & completeness, fused G2 subgroup, `tate_kernel_bls12_381_h1_inv`, `g1_nonzero_not_order3`, `tate_shift_cannot_land_on_order3`, `tate_kernel_g1_omission_soundness`, order-3 `(0, 2)` malleability | `witness_bls12_381.rs` non-subgroup `A`/`B`/`C`, `A+(0,2)`, `A=(0,2)` (both modes), non-canonical `>= p` raw bit injections | Standard BLS12-381 group/CM endomorphism axioms assumed by abstract `AddGroup` theorems |
| Novakovic–Eagen & Torus (`NovakovicEagen.lean`) | `ne_general_soundness`, `ne_bls12_381_soundness`/`completeness`/`groth16_equivalence`, `ne_zero_c_forgery_blocked`, `line_rescaling_invariance`, `gt_decoupling_e_power`/`3e_power`, `torus_t2_factor_invariance`, `torus_t2_step_sound`, `symmetric_signed_window_exact`, `cube_injective_on_mu_r`, `order_two_trivial_in_mu_r` | `gt_table.rs` (`w=17`, `L=O`, degenerate VK, `>= 2^253`), `witness_bls12_381.rs` (`c=0`, `c+1`, `c*ω`, tampered steps), full `.v5c` PFHG `ckt-gobble` roundtrip | Classical Fermat/pairing bilinearity in `F_{p^{12}}^*` assumed by abstract `MulGroup` theorems; `Four-Russians` XOR table lowering |
| Axiom gate (`AxiomCheck.lean`) | Compile-time `assertConstructiveAxioms` across all 81 theorems | Run automatically in `scripts/loop.sh check` | Lean kernel soundness |
