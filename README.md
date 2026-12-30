# Witness-Assisted BLS12-381 Groth16 Verifier

A witness-assisted BLS12-381 Groth16 boolean-circuit verifier built on `alpenlabs/g16` (`integration/bls12-381` at `4619788`). It reduces the SP1 Groth16 verifier circuit to **567.2M AND gates (8.45 GiB PFHG at 16 B/AND)** with full G1 and G2 subgroup checks, or **522.4M AND gates (7.79 GiB PFHG)** in an optional Tate-kernel variant.

All gates are strictly `{XOR, AND}`, compatible with `g16gen`, `.v5a`/`.v5c`, and `ckt-gobble` PFHG, with zero Fiat-Shamir heuristics. Soundness is backed by 81 constructive Lean 4 theorems (zero `sorry`, zero `native_decide`, zero `Classical.choice`) and 16 adversarial and end-to-end tests.

## Headline Comparison

Measured with `g16gen measure` on the SP1 `odd-popcount/m.proof` fixture (PFHG size at 16 B/AND):

| Implementation | Mode | AND Gates | PFHG Size | Emitted Gates | vs Baseline | vs `#183` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| `alpenlabs/g16` (`4619788`) | Pure drop-in | 6,540,326,361 | 97.46 GiB | 27,553,164,541 | 1.00× | 0.28× |
| `alpenlabs/g16#183` | Pure drop-in | ~1,839,000,000 | ~27.40 GiB | ~6,625,000,000 | 3.56× | 1.00× |
| **Witness-assisted (full sound, default)** | Evaluator hints (18,325 B) | **567,172,591** | **8.45 GiB** | **2,566,728,254** | **11.53×** | **3.24×** |
| **Witness-assisted (Tate-kernel variant)** | Evaluator hints (11,562 B) | **522,448,491** | **7.79 GiB** | **2,400,044,302** | **12.52×** | **3.52×** |

## Quickstart

```sh
# Clone alpenlabs/g16 at 4619788, apply patches/g16-witness-opt.patch, and run all gates
./scripts/setup_g16.sh && ./scripts/loop.sh all

# Individual stages (after setup_g16.sh)
./scripts/loop.sh check
./scripts/loop.sh test
./scripts/loop.sh micro
./scripts/loop.sh sp1

# Build and audit Lean 4 proofs directly
cd lean && lake build
```

## How It Works

- **Base arithmetic:** Sparse 3p-Montgomery reduction exploits `3p = x^6 - 2x^5 + 2x^3 + x + 1` with factored `u0 = 1 + 2^32 + 2^41 (2^3 - 1)(2^4 - 1)` (`16,900` ANDs per reduction). Combined with Toom-5 multiplication (`99,572` ANDs per `Fq` mul, `66,759` ANDs per square), a 23-point exact-Z `Fq12` multiplier (`2.91M` ANDs/mul, `2.02M` ANDs/square), and an 11-point exact-Z `Fq6` multiplier with fused signed multiply-subtract.
- **Pairing check (Novakovic–Eagen, ePrint 2024/640):** Uses the exponent `p^7 + x`, which has unit cofactor with `(p^12 - 1) / r` (verified via an explicit Bézout certificate in Lean 4). This removes the cofactor witness entirely and collapses final exponentiation to folding a range-checked `c != 0` inside the Miller loop.
- **Fixed-base `G_T` exponentiation on the torus `T_2(Fq6)`:** Pulls `e(alpha, beta)` and `e(L, gamma)` out of the Miller loop using `(3E)^(-1) mod r`. Representatives `g0 / g1` in `Fq6` halve the bit width, evaluated with signed `w = 17` windows and Four-Russians XOR lookups (`31.02M` ANDs total for the entire public-input MSM and pairing).
- **Curve-scaled 2-pairing Miller loop and witnessed affine arithmetic:** Proof points `(A, B, C)` arrive as uncompressed affine coordinates with canonical `< p`, on-curve, and subgroup checks. Curve scaling `s^2 * a.x = ±1` eliminates 68 variable multiplications and witnessed affine chord slopes reduce the Miller loop to `490.29M` ANDs (`22.36M` ANDs per G1 subgroup check via CM `[1 - x]Q`).

## Primary Input Split (BitVM3 / Mosaic)

Total primary inputs grow to `146,596` bits (`18,325` bytes) in full-sound mode (`92,494` bits in Tate-kernel mode), but zero extra bytes are committed on-chain:

| Partition | Bits | Bytes | Binding |
| :--- | ---: | ---: | :--- |
| Public input | 288 | 36.0 B | On-chain committed |
| Uncompressed affine `(A, B, C)` + infinity flags | 3,051 | 381.4 B | On-chain committed |
| **On-chain committed subtotal** | **3,339** | **417.4 B** | **0 extra on-chain bytes for hints** |
| Evaluator-only advice (`c`, `s`/`neg_s`, `c_y_inv`, torus steps, G1 subgroup, G2 slopes) | 143,257 | 17,907.1 B | Untrusted OT extension (~2.29 MB one-time setup vs 19–89 GiB saved in garbled tables) |

## End-to-End `.v5a` / `.v5c` / `ckt-gobble` Benchmark

Measured on `odd-popcount/m.proof` (full-sound target) with single-pass garbling, two evaluators, and two cleartext executors, followed by standalone `ExecTask`:

| Metric | Value | Note |
| :--- | ---: | :--- |
| AND gates / PFHG table | 567,172,591 / **8.4515 GiB** | Exact 16 B/AND (`9,074,761,456` B) |
| XOR / Emitted gates | 1,999,555,663 / 2,566,728,254 | Exact 0-gate parity |
| `.v5a` / `.v5c` size | 39.74 GiB / 28.99 GiB | Checksums pass |
| `peak_scratch_slots` | 8,836,927 | ~141 MB per instance at 16 B/label |
| `max_fanout` / `max_component_credits` | 32,768 / 32,768 | 50.0% of `Credits::MAX` (65,535) |
| PFHG `1x Garble + 2x Eval + 2x Exec` | **22.85 s** | Full 2.57B-gate `.v5c` stream |
| Standalone cleartext `ExecTask` | **7.38 s** | Exact output match on valid and flipped inputs |

## Soundness, Variant Disclosure & Edge Cases

- **Untrusted evaluator model:** Every hint wire is range-checked (`< p`) and algebraically verified inside the boolean circuit. Wrong `c`, `c = 0`, non-`r`-th residue scaling, tampered scaling/inverse hints, tampered torus steps, off-curve points, non-subgroup points, and forced `dx = 0` / `y = 0` / `P = -Q` / infinity slopes all evaluate to `false`.
- **Tate-kernel variant tradeoff:** Omitting G1 subgroup checks on `A` and `C` saves `44.7M` ANDs (`0.66 GiB`). Because `gcd(h_1, r) = 1` and `B` is checked in `G_2`, the Tate pairing kills `h_1`-torsion on valid proofs, but allows order-3 cofactor malleability `(A + (0, 2), B, C)`. The default full-sound target keeps G1 and G2 subgroup checks enabled.
- **Completeness edge cases (soundness is unconditional):**
  - On `T_2(Fq6)`, `c1 = 0` iff `g = 1` (since `r` is odd). Key-dependent entries are checked deterministically before emitting gates; runtime step denominator zero occurs with probability at most `14 / r` (~`2^-251`) and is rejected by the circuit.
  - Only order-3 points `(0, ±2)` have `x = 0` on BLS12-381 G1, so `a.x = 0` is impossible on `G_1 \ {O}` and cannot be reached by shifting with `h_1`-torsion in Tate-kernel mode. Pure torsion `A = (0, ±2)` is rejected in both modes.
  - Since `#E(Fp)` is odd, there are zero 2-torsion points (`y = 0`), so line normalization `c.y != 0` always holds on finite curve points.
  - Malformed verifying keys (`O`, non-subgroup points, wrong `gamma_abc_g1` length) and degenerate proof points (`A, B, C, L = O`) are rejected before emitting gates.

## Formal Verification & Testing

- **Lean 4 (`lean/`, v4.33.1, zero Mathlib):** 81 theorems enforced by `Toolkit.AxiomAudit` to depend only on `[propext, Quot.sound]` (zero `sorry`, zero `native_decide`, zero `Classical.choice`). Covers BLS12-381 parameters and Bézout certificates, sparse 3p-Montgomery and exact-Z arithmetic, affine chord and curve-scaling uniqueness, subgroup and Tate-kernel soundness (including the order-3 malleability theorem), and Novakovic–Eagen + Torus `T_2` equivalence.
- **Rust tests (16/16 passing):** Covers valid SP1 proofs (`m.proof`, `n.proof`), flipped public inputs, swapped values, negated/off-curve/non-subgroup points, raw bit-level non-canonical `>= p` injections, tampered `c`/slopes/torus steps, malformed verifying keys, extreme `p - 1` limbs, and explicit Tate-kernel order-3 malleability.

## Repository Layout

- `patches/g16-witness-opt.patch` — Clean diff against `alpenlabs/g16` (`4619788`).
- `scripts/setup_g16.sh` — Clones `alpenlabs/g16` at `4619788` and applies the patch.
- `scripts/loop.sh` — Verification gate (retired symbols, `fmt`, `clippy`, Lean 4 audit, tests, counts, exact measurements).
- `lean/` — Standalone Lean 4 proof suite and axiom audit gate.
- `STATE.md` — Full scoreboard across iterations and micro-gadgets.
- `DEAD_ENDS.md` — Rejected optimizations with exact measurements.
