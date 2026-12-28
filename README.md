# Witness-Assisted BLS12-381 Groth16 Garbled-Circuit Verifier (`[C5]`)

Standalone, reproducible, formally verified witness-assisted BLS12-381 Groth16 boolean-circuit verifier targeting **< 500M–650M AND gates (< 8–10 GiB PFHG garbled tables @ 16 B/AND)** — strictly `{XOR, AND}` compatible with `g16gen` / `v5a` / `v5c` / `ckt-gobble`, and backed by a zero-`sorry`, zero-`native_decide`, constructive Lean 4 soundness proof suite (`Toolkit.AxiomAudit`).

## Headline Comparison (Real SP1 BLS12-381 Proof Circuit)

| Implementation | Mode | AND Gates | PFHG GiB (16 B/AND) | Emitted Gates | Speedup vs Baseline |
| :--- | :--- | ---: | ---: | ---: | ---: |
| Upstream `alpenlabs/g16` (`4619788`) | Pure drop-in | 6,540,326,361 | 97.46 GiB (104.6 GB) | 27,553,164,541 | 1.00× |
| Our PRs `#176` (`78b1d52`) + `#177` (`c7e8271`) + 2B (`5523a2d`) | Pure drop-in | 3,030,363,987 | 45.15 GiB (48.5 GB) | 11,702,652,160 | 2.16× |
| Competing draft PR `alpenlabs/g16#183` | Pure drop-in | ~1,839,000,000 | ~27.40 GiB (29.4 GB) | ~6,625,000,000 | 3.56× |
| **This repo — Layer 1 (drop-in)** | Pure drop-in | _TBD (M1)_ | _TBD_ | _TBD_ | _TBD_ |
| **This repo — Full sound (`check_g1_subgroup = true`)** | Witness-assisted (15.06 KiB) | _TBD (M3, target < 650M)_ | _TBD (< 10 GiB)_ | _TBD_ | _TBD (> 10×)_ |
| **This repo — Tate-kernel variant (`check_g1_subgroup = false`)** | Witness-assisted (8.45 KiB) | _TBD (M3, stretch < 550M)_ | _TBD_ | _TBD_ | _TBD (> 12×)_ |

> Live measured values are tracked per iteration in [`STATE.md`](STATE.md). Rejected ideas are logged in [`DEAD_ENDS.md`](DEAD_ENDS.md).

## Architecture Overview

The verifier splits cleanly into two layers inside an isolated clone of `alpenlabs/g16` (`integration/bls12-381 @ 4619788`, branch `witness-opt` inside `g16/`):

### Layer 1 — Pure Drop-In Field & Bigint Foundation
1. **Free-XOR selectors & 2-level Toom-Cook (`bigint/mul.rs`, `bigint/bitheap.rs`):**
   - 1-AND Free-XOR `selector` / `full_adder` / 4-AND `2×2` mul / 1-AND `2×2` square.
   - Toom-4 + Toom-3 + Karatsuba + BitHeap 3:2 CSA + Lefevre CSE const-mul.
2. **Factored Causal `3p`-Montgomery Reduction (`bls12_381/fq/montgomery.rs`):**
   - Exploits BLS12-381's sparse polynomial:
     $$3p = x^6 - 2x^5 + 2x^3 + x + 1 = u^6 + 2u^5 - 2u^3 - u + 1, \quad u = -x = 2^{16} u_0$$
   - Exploits the exact 4-add factorization:
     $$u_0 = 0\text{xd20100000001} = 1 + 2^{32} + 2^{41} \cdot 105 = 1 + 2^{32} + 2^{41}(2^3 - 1)(2^4 - 1)$$
     Each streaming multiplication $y = a \cdot u_0$ uses only 4 shift-add/sub stages (`t1 = 8a - a`, `t2 = 16t1 - t1`, `y = a + (a << 32) + (t2 << 41)`).
   - Evaluates $Z = T + Q - A - 2C + 2E + F$ causally LSB-to-MSB for $k = 0 \dots 765$, fusing $F = E \cdot u_0 \ll 96$ directly into $Z$. Because every term involving $Q$ other than $+Q$ is shifted by $\ge 16$ bits, $Q[k]$ is set to the parity of all other inputs in column $k < 381$ using the zero-AND (`a + a = 2a`) and 1-carry (`a + b + (a \oplus b) = 2(a \lor b)`) identities.
   - Outputs $S = Z \gg 381 \in [0, 4p)$, reduced to $[0, p)$ in two conditional subtractions (`sub 2p` skipping LSB, then `sub p`).
3. **Lazy 3-Square `Fq2` & 11-pt / 8-pt DFT-4 `Fq12` (`fq2.rs`, `fq12.rs`):**
   - 3-square `Fq2::square`: $(a + bu)^2 = (a^2 - b^2) + ((a+b)^2 - a^2 - b^2)u$ beats 2-mul `Fq2::square` because $3 \cdot \text{sq}(381) < 2 \cdot \text{mul}(381)$.
   - 11-point DFT-4 over `Fq2[w]/(w^6 - \xi)` at $\{0, \infty, \pm 1, \pm u, \pm(1+u), \pm(1-u), 2\}$ backed only by exact `half`, `div3`, and `div5`.
   - 8-point DFT-4 monic sparse product for degree-3 lines (`c4 = 1`) backed only by `div5`.

### Layer 2 — Witness-Assisted Verifier
1. **Novakovic–Eagen Pairing Proof (`ePrint 2024/640`) with $\lambda = p^7 + x$ (unit cofactor $d' = 1$, zero $w_i$):**
   - Let $E = (p^{12} - 1)/r$. Because $\gcd(p^7 + x, p^{12} - 1) = r$ and $\gcd(p^7 + x, E) = 1$, there exists an explicit integer Bézout certificate $k(p^7 + x) - tE = 1$.
   - The residue coset group has order **1** — zero `w_i` witness bits are required!
   - Folding `c` directly into the 63-step Miller loop (initialize `f = c`, multiply by `c` at the 5 set bits of $|x|$) produces $f_{\text{acc}} = c^{|x|} \cdot f_{\text{pos\_scaled}}$.
   - Checking `c` canonical `< p`, `c != 0`, and `f_acc == Frob_7(c) * T_inv` (where `T_inv = e(alpha, beta).conj()` before final exp, adjusted for the exact rescaled-line pairing constant) collapses `final_exponentiation` (~1.07B ANDs) to ~17M ANDs!
   - **Important:** Because rescaled lines multiply `f_pos` by a scalar $\kappa \in \mathbb{F}_{p^2}^* \subset \mathbb{F}_{p^6}^*$ with $\kappa^E = 1$, the host prover MUST compute `f_pos_scaled` using the exact same rescaled line equations and set $c = (f_{\text{pos\_scaled}} \cdot T_{\text{inv}}^{-1})^k$.
2. **Uncompressed Affine Proof Inputs `(A, B, C)`:**
   - Direct canonical `< p` range checks, explicit infinity flags, and on-curve checks ($y^2 = x^3 + 4$ on $E(\mathbb{F}_p)$ and $y^2 = x^3 + 4(1+u)$ on $E'(\mathbb{F}_{p^2})$), replacing in-circuit square-root decompression.
3. **CM $\mathbb{Z}[\omega]$ Witness-Checked G1 Subgroup Check (`A = [1 - x] Q_A`, `C = [1 - x] Q_C`):**
   - Because $\pi - 1 = \frac{x-1}{3}\gamma$ with $N(\gamma) = 3r$ in $\text{End}(E) = \mathbb{Z}[\omega]$, every point $Q \in E(\mathbb{F}_p)$ satisfies $[(1 - x)r]Q = \mathcal{O}$. Thus verifying $P = [1 - x]Q$ with on-curve $Q$ proves $P \in G_1$ unconditionally (half the cost of $[x^2]P = -\phi(P)$!).
   - Full G1 + G2 subgroup checks are **enabled by default** (`WitnessVerifyConfig { check_g1_subgroup: true }`).
4. **Curve-Scaled Affine Miller Loop + Fused G2 Subgroup + `w=8` Pre-Multiplied `L_23` Lines:**
   - Verify `A.x * a_x_inv == 1` and `A.y * a_y_inv == 1` (always valid for $A \in G_1 \setminus \{\mathcal{O}\}$).
   - Set $s = -A_x \cdot a_{y,\text{inv}}$, $\alpha = A_y^2 \cdot a_{x,\text{inv}}^3$, and $\tilde{B} = (s^2 B_x, s^3 B_y)$.
   - Every affine G2 doubling enforces `T.y != 0 && 2*T.y*lam == 3*T.x^2`; every affine G2 addition enforces `T.x != B_tilde.x && (T.x - B_tilde.x)*lam == T.y - B_tilde.y`.
   - At loop end, fuse the G2 subgroup check via $\tilde{T} = (s^2 \psi_x(B), -s^3 \psi_y(B))$.
   - Normalize `-gamma` and `-delta` constant lines by $c_2$ (`check_key_witness` rejects any finite VK with $c_2 = 0$), and precompute `w=8` odd-multiple tables for the 7 fixed runtime `Fq` scalars `(L.x, L.y, C.x, C.y, L.x*C.x, L.x*C.y, C.x*L.y)`.
5. **Free-XOR Affine-Table G1 MSM (`w = 11`):**
   - One-hot demux + Four-Russians 8-bit XOR table lookup (0 ANDs for table lookup!) with 22 witnessed affine additions + 1 complete `bias` addition.

## Threat Model & Variant Disclosure

- **Soundness Model:** The evaluator is **completely untrusted**. Every hint wire is strictly range-checked (`< p`) and algebraically verified inside the boolean circuit. Passing `c = 0`, wrong `c`, wrong inverses, tampered chord slopes (including forced `dx = 0`, `y = 0`, `P == Q`, `P == -Q`, or infinity inputs), off-curve witnesses, or non-subgroup points always outputs `false`.
- **Default (`bls12-381-sp1-witness`, `check_g1_subgroup = true`):** 100% sound Groth16 verification with full G1 and G2 subgroup checks.
- **Documented Variant (`bls12-381-sp1-witness-tate`, `check_g1_subgroup = false`):** Omits the G1 subgroup checks on `A` and `C`. Because `gcd(h_1, r) = 1` and `B` is subgroup-checked in `G_2`, the Tate pairing kills the `h_1`-torsion on valid proofs (`e(A + T, B) = e(A, B)` for $T \in E(\mathbb{F}_p)[h_1]$). **Tradeoff:** This allows **cofactor malleability** (`(A + T, B, C)` with order-3 $T = (0, 2)$ is accepted!). It must only be used where Groth16 proof uniqueness / non-malleability is enforced externally. Both soundness and malleability are explicitly proved in Lean 4 (`SubgroupSoundness.lean`).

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

## Projected AND-Gate Budget (Full Sound `check_g1_subgroup = true`)

| Component | Projected ANDs | Share | Notes |
| :--- | ---: | ---: | :--- |
| BLAKE3 public digest | 0.01M | 0.0% | 36-byte SP1 input |
| Input ranges + affine on-curve `(A, B, C)` | 1.50M | 0.2% | Canonical `< p` + $y^2 = x^3 + b$ |
| Free-XOR affine G1 MSM (`w = 11`, witnessed) | 6.00M | 0.9% | 22 distinct-or-inf + 1 complete add |
| Witnessed inverses + curve scaling `(s, α, B̃)` | 1.50M | 0.2% | `A.x * inv = 1`, `A.y * inv = 1` |
| CM `[1-x]Q` G1 subgroup checks (`A` and `C`) | 42.00M | 6.5% | `2 × (63 dbl + 6 add)` witnessed |
| Miller loop: `63` `Fq12::square` (11-pt DFT-4, 3-sq `Fq2`) | 122.00M | 19.0% | Lazy `Fq` reduction |
| Miller loop: `63` affine G2 doublings + `5` adds | 83.00M | 12.9% | Curve-scaled `c4 = 1`, `L1.c1 = λ̃` |
| Miller loop: `68` `w=8` `L_23` + `L_1*L_23` + `f*L_123` | 368.00M | 57.3% | Pre-mult constant lines + 7-mul `L_1*L_23` |
| Fused G2 subgroup check `ψ(B) == -T` | 0.40M | 0.1% | Free from loop endpoint |
| Novakovic–Eagen `p^7 + x` (`5` muls + `Frob_7` + `T_inv`) | 18.00M | 2.8% | Zero `w_i`, zero `final_exp` |
| **Projected Total (Full Sound)** | **~642M** | **100%** | **~9.57 GiB PFHG** (target `< 650M`, optimizing toward `< 500–595M`) |
| **Projected Total (Tate-kernel Variant)** | **~600M** | | **~8.94 GiB PFHG** |

## Reproduction Commands

```sh
# Full verification gate (retired symbols, fmt, clippy, Lean 4 AxiomAudit, tests, micro, SP1 counts & exact)
./scripts/loop.sh all

# Individual stages
./scripts/loop.sh check
./scripts/loop.sh test
./scripts/loop.sh micro
./scripts/loop.sh sp1

# Direct Lean 4 build & axiom audit
cd lean && lake build
```

## Formal Verification (`lean/`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide`, constructive Lean 4 (`v4.33.1`) enforced by `Toolkit.AxiomAudit.assertConstructiveAxioms` (allowing only `[propext, Quot.sound]`):
- `Params.lean`: BLS12-381 `p, r, x, 3p` polynomial, 4-add `u_0` factorization, divisibility, and Bézout certificates.
- `Montgomery3p.lean`: Factored causal `3p`-Montgomery congruence, `< 4p` bound, 2-step reduction, causal `Q[k]` identities, witness inversion soundness, 3-square `Fq2`, and 11-pt / 8-pt DFT-4 exactness.
- `AffineChord.lean`: Chord/tangent slope uniqueness, `dx == 0` forgery prevention, complete affine addition soundness, and curve-scaling isomorphism.
- `SubgroupSoundness.lean`: Uncompressed canonical/on-curve checks, CM $\mathbb{Z}[\omega]$ `[1-x]Q` G1 subgroup soundness & completeness, fused G2 subgroup soundness, and Tate-kernel G1-omission soundness + explicit order-3 cofactor malleability.
- `NovakovicEagen.lean`: General and BLS12-381 `p^7 + x` pairing soundness/completeness, `c != 0` guard necessity, and line-rescaling invariance.
- `AxiomCheck.lean`: Compile-time `assertConstructiveAxioms` gate + `#print axioms`.
