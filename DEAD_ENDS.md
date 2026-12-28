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

_(Experiments rejected during Milestones 1–4 will be logged here with exact measured numbers.)_
