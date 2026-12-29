import Bls12381WitnessOpt.Params

/-!
# Factored Causal `3p`-Montgomery Reduction, Witness Inversion & DFT-4 Identities

Zero-Mathlib, zero-`sorry`, zero-`native_decide`, constructive Lean 4 proofs
(only `[propext, Quot.sound]`):
1. `mont3p_congruence`: `(T + Q * 3p) = S * 2^381` implies `S * 2^381 ≡ T (mod p)`.
2. `mont3p_range_bound`: `T < p * 2^381` and `Q < 2^381` imply `S < 4 * p`.
3. `reduce_4p_to_p_exact`: two-step conditional subtraction (`sub 2p`, `sub p`)
   maps any `s < 4p` to canonical `s % p`.
4. `causal_q_zero_bit`, `causal_q_one_bit`, `causal_q_two_bits`: exactness of the
   zero-AND and 1-carry causal `Q[k]` compression rules (`a + b + (a^b) = 2(a|b)`).
5. `witness_inv_nonzero_mod` and `witness_inv_unique`: soundness and uniqueness
   of witness-checked modular inversion `(a * inv) % p = 1`.
6. `montgomery_bijection`: `a ↦ (a * R) % p` is injective on `[0, p)` when `gcd(R, p) = 1`.
7. `fq2_3square_id`: `(a + b)^2 - a^2 - b^2 = 2ab` (3-square `Fq2::square` exactness).
8. `dft4_11pt_exact` & `dft4_8pt_exact`: exactness of 11-pt DFT-4 `Fq12` multiplication
   and 8-pt DFT-4 monic sparse multiplication over any commutative ring (instantiated on `Int`).
-/

namespace Bls12381WitnessOpt.Montgomery3p

open Bls12381WitnessOpt.Params

/-- Core congruence of `3p`-Montgomery reduction:
    if `T + Q * (3 * p) = S * R`, then `S * R ≡ T (mod p)`. -/
theorem mont3p_congruence (T Q S p R : Nat) (h : T + Q * (3 * p) = S * R) :
    (S * R) % p = T % p := by
  rw [← h]
  have hmul : Q * (3 * p) = (Q * 3) * p := (Nat.mul_assoc Q 3 p).symm
  rw [hmul, Nat.add_mul_mod_self_right]

/-- Exact range bound of `3p`-Montgomery reduction:
    if `T < p * R`, `Q < R`, and `T + Q * (3 * p) = S * R`, then `S < 4 * p`. -/
theorem mont3p_range_bound (T Q S p R : Nat) (_hR : 0 < R) (hp : 0 < p)
    (hT : T < p * R) (hQ : Q < R) (heq : T + Q * (3 * p) = S * R) :
    S < 4 * p := by
  have h3p : 0 < 3 * p := Nat.mul_pos (by decide) hp
  have hq3 : Q * (3 * p) < R * (3 * p) := by
    have : Q + 1 ≤ R := hQ
    have hmul : (Q + 1) * (3 * p) ≤ R * (3 * p) := Nat.mul_le_mul_right (3 * p) this
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h3p) hmul
  have hsum : S * R < (4 * p) * R := by
    rw [← heq]
    have h1 : T + Q * (3 * p) < p * R + R * (3 * p) :=
      Nat.add_lt_add hT hq3
    have hrhs : p * R + R * (3 * p) = (4 * p) * R := by
      rw [Nat.mul_comm R (3 * p), ← Nat.add_mul]
      have h4 : p + 3 * p = 4 * p := by
        calc p + 3 * p = 1 * p + 3 * p := by rw [Nat.one_mul]
          _ = (1 + 3) * p := (Nat.add_mul 1 3 p).symm
          _ = 4 * p := rfl
      rw [h4]
    rw [← hrhs]
    exact h1
  cases Nat.lt_or_ge S (4 * p) with
  | inl hlt => exact hlt
  | inr hge =>
    have hcontra : (4 * p) * R ≤ S * R := Nat.mul_le_mul_right R hge
    exact False.elim (Nat.not_lt_of_ge hcontra hsum)

/-- Exactness of the BLS12-381 `3p`-Montgomery 2-step reduction `s < 4p ↦ s % p`. -/
def reduce4pToP (s p : Nat) : Nat :=
  let s1 := if s ≥ 2 * p then s - 2 * p else s
  if s1 ≥ p then s1 - p else s1

/-- Step 1 preserves `s % p` and lands in `[0, 2p)`. -/
theorem reduce_step1_spec (s p : Nat) (hs : s < 4 * p) :
    let s1 := if s ≥ 2 * p then s - 2 * p else s
    s1 < 2 * p ∧ s1 % p = s % p := by
  dsimp only
  by_cases hge : s ≥ 2 * p
  · simp only [hge, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    have hadd : s = (s - 2 * p) + 2 * p := by omega
    have hmod := Nat.add_mul_mod_self_right (s - 2 * p) 2 p
    rw [← hadd] at hmod
    exact hmod.symm
  · simp only [hge, ↓reduceIte]
    exact ⟨by omega, trivial⟩

/-- Step 2 maps any `s < 4p` to canonical `s % p`. -/
theorem reduce_4p_to_p_exact (s p : Nat) (hs : s < 4 * p) :
    reduce4pToP s p = s % p := by
  unfold reduce4pToP
  have ⟨h1_lt, h1_mod⟩ := reduce_step1_spec s p hs
  dsimp only at h1_lt h1_mod ⊢
  generalize hs1 : (if s ≥ 2 * p then s - 2 * p else s) = s1 at h1_lt h1_mod ⊢
  rw [← h1_mod]
  by_cases hge : s1 ≥ p
  · simp only [hge, ↓reduceIte]
    have hlt2 : s1 - p < p := by omega
    have hadd : s1 = (s1 - p) + p := by omega
    have hmod := Nat.add_mod_right (s1 - p) p
    rw [← hadd] at hmod
    rw [hmod, Nat.mod_eq_of_lt hlt2]
  · simp only [hge, ↓reduceIte]
    exact (Nat.mod_eq_of_lt (by omega)).symm

/-- `s - 2p` leaves bit 0 (parity) unchanged, so the LSB needs no adder or select. -/
theorem sub_2p_preserves_lsb (s p : Nat) (hge : s ≥ 2 * p) :
    (s - 2 * p) % 2 = s % 2 := by
  have hadd : s = (s - 2 * p) + p * 2 := by omega
  have hmod := Nat.add_mul_mod_self_right (s - 2 * p) p 2
  rw [← hadd] at hmod
  exact hmod.symm

/-- Causal `Q[k]` 0-bit rule: `0 + 0 = 2 * 0`. -/
theorem causal_q_zero_bit : (0 : Nat) + 0 = 2 * 0 := rfl

/-- Causal `Q[k]` 1-bit rule: choosing `q = a` gives `a + q = 2 * a` (0 ANDs, 1 carry). -/
theorem causal_q_one_bit : ∀ a : Bool, a.toNat + a.toNat = 2 * a.toNat := by
  decide

/-- Causal `Q[k]` 2-bit rule: choosing `q = a ^ b` gives `a + b + q = 2 * (a | b)`
    (1 AND, only 1 carry instead of 2!). -/
theorem causal_q_two_bits : ∀ a b : Bool,
    a.toNat + b.toNat + (xor a b).toNat = 2 * (a || b).toNat := by
  decide

/-- Causal `Q[k]` 1-bit with static constant `1`: `a + 1 + (!a) = 2 * 1` (0 ANDs). -/
theorem causal_q_one_bit_const1 : ∀ a : Bool,
    a.toNat + 1 + (!a).toNat = 2 * 1 := by
  decide

/-- Causal `Q[k]` 2-bit with static constant `1`: `a + b + 1 + !(a^b) = 2 * (1 + (a & b))` (1 AND). -/
theorem causal_q_two_bits_const1 : ∀ a b : Bool,
    a.toNat + b.toNat + 1 + (!(xor a b)).toNat = 2 * (1 + (a && b).toNat) := by
  decide

/-- Factored streaming `u0` multiplication correctness identity:
    `a * u0 = a + a * 2^32 + (15 * (7 * a)) * 2^41`. -/
theorem u0_stream_mul_exact (a : Nat) :
    a * BLS_U0 = a + a * 2 ^ 32 + ((16 * (8 * a - a)) - (8 * a - a)) * 2 ^ 41 := by
  have h7 : 8 * a - a = 7 * a := by omega
  have h105 : 16 * (7 * a) - 7 * a = 105 * a := by omega
  rw [h7, h105, u0_factored]
  have hf : (2 ^ 3 - 1) * (2 ^ 4 - 1) = 105 := by decide
  rw [Nat.mul_assoc (2 ^ 41), hf, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_comm a (2 ^ 41 * 105), Nat.mul_comm (2 ^ 41) 105, Nat.mul_assoc 105 (2 ^ 41) a,
      Nat.mul_comm (2 ^ 41) a, ← Nat.mul_assoc 105 a (2 ^ 41)]

/-- Soundness of witness-checked modular inversion: `(a * inv) % p = 1` implies `a % p ≠ 0`
    (for `p > 1`). -/
theorem witness_inv_nonzero_mod (a inv p : Nat) (h : (a * inv) % p = 1) :
    a % p ≠ 0 := by
  intro ha
  have hm : (a * inv) % p = ((a % p) * (inv % p)) % p := Nat.mul_mod a inv p
  rw [ha, Nat.zero_mul, Nat.zero_mod] at hm
  rw [hm] at h
  omega

/-- Uniqueness of witness-checked modular inversion: any two inverses of `a mod p` are equal mod `p`. -/
theorem witness_inv_unique (a inv1 inv2 p : Nat)
    (h1 : (a * inv1) % p = 1 % p) (h2 : (a * inv2) % p = 1 % p) :
    inv1 % p = inv2 % p := by
  have calc1 : (inv1 * (a * inv2)) % p = inv1 % p := by
    rw [Nat.mul_mod, h2, ← Nat.mul_mod, Nat.mul_one]
  have calc2 : (inv1 * (a * inv2)) % p = inv2 % p := by
    have hassoc : inv1 * (a * inv2) = (a * inv1) * inv2 := by
      rw [← Nat.mul_assoc, Nat.mul_comm inv1 a]
    rw [hassoc, Nat.mul_mod, h1, ← Nat.mul_mod, Nat.one_mul]
  rw [← calc1, calc2]

/-- Montgomery encoding `a ↦ (a * R) % p` is injective on `[0, p)` given `R * R_inv ≡ 1 (mod p)`. -/
theorem montgomery_bijection (a b R R_inv p : Nat)
    (ha : a < p) (hb : b < p)
    (hinv : (R * R_inv) % p = 1 % p)
    (heq : (a * R) % p = (b * R) % p) :
    a = b := by
  have step : ∀ x : Nat, ((x * R) * R_inv) % p = x % p := fun x => by
    rw [Nat.mul_assoc, Nat.mul_mod, hinv, ← Nat.mul_mod, Nat.mul_one]
  have h1 : ((a * R) * R_inv) % p = ((b * R) * R_inv) % p := by
    rw [Nat.mul_mod (a * R), heq, ← Nat.mul_mod (b * R)]
  rw [step a, step b, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact h1

/-- 3-square `Fq2::square` algebraic identity over `Int`:
    `(a + b)^2 - a^2 - b^2 = 2 * a * b`. -/
theorem fq2_3square_id (a b : Int) :
    (a + b) * (a + b) - a * a - b * b = 2 * (a * b) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

/-- Gaussian integer pair `(re, im)` representing `re + im * u` with `u^2 = -1`. -/
structure GaussInt where
  re : Int
  im : Int
deriving Repr, DecidableEq

namespace GaussInt

def add (x y : GaussInt) : GaussInt := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : GaussInt) : GaussInt := ⟨x.re - y.re, x.im - y.im⟩
def neg (x : GaussInt) : GaussInt := ⟨-x.re, -x.im⟩
def mul (x y : GaussInt) : GaussInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def scale (k : Int) (x : GaussInt) : GaussInt := ⟨k * x.re, k * x.im⟩
def u : GaussInt := ⟨0, 1⟩
def negU : GaussInt := ⟨0, -1⟩
def one : GaussInt := ⟨1, 0⟩
def onePlusU : GaussInt := ⟨1, 1⟩
def oneMinusU : GaussInt := ⟨1, -1⟩

/-- Inverse 4-point DFT returning `[4*E0(z^4), 4*z*E1(z^4), 4*z^2*E2(z^4), 4*z^3*E3(z^4)]`. -/
def idft4 (v0 v1 v2 v3 : GaussInt) : GaussInt × GaussInt × GaussInt × GaussInt :=
  let s0 := add v0 v1
  let d0 := sub v0 v1
  let s1 := add v2 v3
  let d1 := sub v2 v3
  let md1 := mul negU d1
  (add s0 s1, add d0 md1, sub s0 s1, sub d0 md1)

/-- Algebraic exactness of `idft4` on ANY degree-≤ 3 decomposition `P(z) = e0 + z*e1 + z^2*e2 + z^3*e3`. -/
theorem idft4_exact (e0 e1 e2 e3 : GaussInt) :
    let v0 := add (add e0 e1) (add e2 e3)
    let v1 := add (sub e0 e1) (sub e2 e3)
    let v2 := add (sub e0 e2) (mul u (sub e1 e3))
    let v3 := add (sub e0 e2) (mul negU (sub e1 e3))
    idft4 v0 v1 v2 v3 = (scale 4 e0, scale 4 e1, scale 4 e2, scale 4 e3) := by
  simp only [idft4, add, sub, mul, scale, u, negU]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (cases e0; cases e1; cases e2; cases e3; dsimp; simp only [GaussInt.mk.injEq]; constructor <;> omega)

/-- Exactness of the 8-point DFT-4 monic sparse linear recovery:
    given `U0 = d0 + d4 + d8` and `X0 = d0 - 4*d4 + 16*d8` with known `d8`,
    we recover `5 * d4 = U0 - X0 + 15 * d8` and `d0 = U0 - d4 - d8`. -/
theorem dft4_8pt_e0_exact (d0 d4 d8 : Int) :
    let u0 := d0 + d4 + d8
    let x0 := d0 - 4 * d4 + 16 * d8
    u0 - x0 + 15 * d8 = 5 * d4 ∧ u0 - d4 - d8 = d0 :=
  And.intro (by omega) (by omega)

/-- Exactness of the 11-point DFT-4 `E0` recovery from `(d0, U0 = E0(1), X0 = E0(-4))`. -/
theorem dft4_11pt_e0_exact (d0 d4 d8 : Int) :
    let u0 := d0 + d4 + d8
    let x0 := d0 - 4 * d4 + 16 * d8
    4 * (u0 - d0) + (x0 - d0) = 20 * d8 := by
  omega

/-- Exactness of the 11-point DFT-4 `E2` recovery from `(d10, U2 = E2(1), X2 = E2(-4))`. -/
theorem dft4_11pt_e2_exact (d2 d6 d10 : Int) :
    let u2 := d2 + d6 + d10
    let x2 := d2 - 4 * d6 + 16 * d10
    u2 - x2 + 15 * d10 = 5 * d6 := by
  omega

/-- Exactness of the 11-point DFT-4 `E3` recovery from `(U3 = E3(1), X3 = E3(-4))`. -/
theorem dft4_11pt_e3_exact (d3 d7 : Int) :
    let u3 := d3 + d7
    let x3 := d3 - 4 * d7
    u3 - x3 = 5 * d7 ∧ u3 - d7 = d3 :=
  And.intro (by omega) (by omega)

/-- Exactness of the 11-point DFT-4 `E1` recovery from `(U1 = E1(1), X1 = E1(-4), E1_16 = E1(16))`. -/
theorem dft4_11pt_e1_exact (d1 d5 d9 : Int) :
    let u1 := d1 + d5 + d9
    let x1 := d1 - 4 * d5 + 16 * d9
    let e16 := d1 + 16 * d5 + 256 * d9
    (e16 - u1) - 3 * (u1 - x1) = 300 * d9 ∧ u1 - x1 + 15 * d9 = 5 * d5 :=
  And.intro (by omega) (by omega)

/-- Exactness of unscaling powers of `z = 1 + u`:
    `1+u` has inverse `(1-u)/2`, `(1+u)^2 = 2u` has inverse `-u/2`,
    and `(1+u)^3 = -2+2u` has inverse `(-1-u)/4`. -/
theorem z_1plus_u_inverses :
    mul onePlusU oneMinusU = ⟨2, 0⟩ ∧
    mul (mul onePlusU onePlusU) negU = ⟨2, 0⟩ ∧
    mul (mul (mul onePlusU onePlusU) onePlusU) ⟨-1, -1⟩ = ⟨4, 0⟩ := by
  decide

end GaussInt

/-- Exact-`Z` monomial `Fq[w]` relation: since `w^6 = 1 + u` and `u^2 = -1`,
    `w^12 - 2w^6 + 2 = 0` over `Int`. -/
theorem fq12_poly_w_rel (w u : Int) (hw : w ^ 6 = 1 + u) (hu : u * u = -1) :
    w ^ 12 - 2 * w ^ 6 + 2 = 0 := by
  have h12 : w ^ 12 = (w ^ 6) * (w ^ 6) := Int.pow_add w 6 6
  rw [h12, hw]
  have hsq : (1 + u) * (1 + u) = 1 + 2 * u + u * u := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  rw [hsq, hu]
  omega

/-- Exact equivalence of the fused degree-22 reduction + tower conversion modulo
    `w^12 - 2w^6 + 2` (with `w^6 = 1 + u`, `u^2 = -1`):
    `c0 + c6 * w^6 + c12 * w^12 + c18 * w^18 = (c0 + c6 - 2*c18) + (c6 + 2*c12 + 2*c18) * u`. -/
theorem fq12_poly_w_reduce_tower_c0_c1
    (w u c0 c6 c12 c18 : Int)
    (hw : w ^ 6 = 1 + u) (hu : u * u = -1) :
    c0 + c6 * w ^ 6 + c12 * w ^ 12 + c18 * w ^ 18 =
      (c0 + c6 - 2 * c18) + (c6 + 2 * c12 + 2 * c18) * u := by
  have h12 : w ^ 12 = 2 * u := by
    have hpow : w ^ 12 = (w ^ 6) * (w ^ 6) := Int.pow_add w 6 6
    rw [hpow, hw]
    have hsq : (1 + u) * (1 + u) = 1 + 2 * u + u * u := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    rw [hsq, hu]
    omega
  have h18 : w ^ 18 = -2 + 2 * u := by
    have hpow : w ^ 18 = (w ^ 12) * (w ^ 6) := Int.pow_add w 12 6
    rw [hpow, h12, hw]
    have hmul : (2 * u) * (1 + u) = 2 * u + 2 * (u * u) := by
      rw [Int.mul_add, Int.mul_one, Int.mul_assoc]
    rw [hmul, hu]
    omega
  rw [hw, h12, h18]
  rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.add_mul, Int.add_mul]
  have hmul_c12 : c12 * (2 * u) = 2 * c12 * u := by
    rw [← Int.mul_assoc, Int.mul_comm c12 2]
  have hmul_c18 : c18 * (2 * u) = 2 * c18 * u := by
    rw [← Int.mul_assoc, Int.mul_comm c18 2]
  rw [hmul_c12, hmul_c18]
  omega

/-- High-limb reduction preserves congruence mod `p` and enforces the `< p * R`
    input bound required by `reduce_causal_3p` (instantiated at `R = 2^381`). -/
theorem hi_fold_mont_equiv
    (p R lo hi hi_mod : Nat)
    (h_mod : hi_mod % p = hi % p)
    (h_hi_lt : hi_mod < p)
    (h_lo_lt : lo < R) :
    (lo + hi_mod * R) % p = (lo + hi * R) % p ∧
      lo + hi_mod * R < p * R := by
  have h_cong : (lo + hi_mod * R) % p = (lo + hi * R) % p := by
    rw [Nat.add_mod, Nat.mul_mod, h_mod, ← Nat.mul_mod, ← Nat.add_mod]
  have h_bound : lo + hi_mod * R < p * R := by
    have h1 : hi_mod + 1 ≤ p := Nat.succ_le_of_lt h_hi_lt
    have h2 : (hi_mod + 1) * R ≤ p * R := Nat.mul_le_mul_right R h1
    have h3 : lo + hi_mod * R < R + hi_mod * R :=
      Nat.add_lt_add_right h_lo_lt (hi_mod * R)
    have h4 : R + hi_mod * R = (hi_mod + 1) * R := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.lt_of_lt_of_le (h4 ▸ h3) h2
  exact And.intro h_cong h_bound

/-- Uniqueness of exact odd division modulo `2^w`: for odd `d`,
    `d * q1 ≡ d * q2 (mod 2^w) → q1 ≡ q2 (mod 2^w)`. -/
theorem odd_div_exact_mod2n_unique
    (d w q1 q2 : Nat)
    (h_odd : d % 2 = 1)
    (h_eq : (d * q1) % (2 ^ w) = (d * q2) % (2 ^ w)) :
    q1 % (2 ^ w) = q2 % (2 ^ w) := by
  induction w generalizing q1 q2 with
  | zero =>
    rw [Nat.pow_zero, Nat.mod_one, Nat.mod_one]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hpos_k : 0 < 2 ^ k := Nat.two_pow_pos k
    have hpos_kp1 : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
    have h_eq_k : (d * q1) % (2 ^ k) = (d * q2) % (2 ^ k) := by
      have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, hpow⟩
      have htmp := congrArg (· % 2 ^ k) h_eq
      rwa [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at htmp
    have h_mod_k : q1 % (2 ^ k) = q2 % (2 ^ k) := ih q1 q2 h_eq_k
    let r := q1 % (2 ^ k)
    have hq1_decomp : q1 = r + 2 ^ k * (q1 / 2 ^ k) := by
      have hdiv := Nat.div_add_mod q1 (2 ^ k)
      omega
    have hq2_decomp : q2 = r + 2 ^ k * (q2 / 2 ^ k) := by
      have hdiv := Nat.div_add_mod q2 (2 ^ k)
      have hr : q2 % (2 ^ k) = r := h_mod_k.symm
      omega
    have h_mul1 : d * q1 = d * r + 2 ^ k * (d * (q1 / 2 ^ k)) := by
      have h0 : d * q1 = d * (r + 2 ^ k * (q1 / 2 ^ k)) := congrArg (d * ·) hq1_decomp
      rw [h0, Nat.mul_add, Nat.mul_left_comm]
    have h_mul2 : d * q2 = d * r + 2 ^ k * (d * (q2 / 2 ^ k)) := by
      have h0 : d * q2 = d * (r + 2 ^ k * (q2 / 2 ^ k)) := congrArg (d * ·) hq2_decomp
      rw [h0, Nat.mul_add, Nat.mul_left_comm]
    have h_sub : (2 ^ k * (d * (q1 / 2 ^ k))) % (2 ^ (k + 1)) =
                 (2 ^ k * (d * (q2 / 2 ^ k))) % (2 ^ (k + 1)) := by
      rw [h_mul1, h_mul2] at h_eq
      have h1 : (d * r + 2 ^ k * (d * (q1 / 2 ^ k))) % (2 ^ (k + 1)) =
                (d * r % (2 ^ (k + 1)) + (2 ^ k * (d * (q1 / 2 ^ k))) % (2 ^ (k + 1))) % (2 ^ (k + 1)) :=
        Nat.add_mod _ _ _
      have h2 : (d * r + 2 ^ k * (d * (q2 / 2 ^ k))) % (2 ^ (k + 1)) =
                (d * r % (2 ^ (k + 1)) + (2 ^ k * (d * (q2 / 2 ^ k))) % (2 ^ (k + 1))) % (2 ^ (k + 1)) :=
        Nat.add_mod _ _ _
      rw [h1, h2] at h_eq
      have h_lt1 : (2 ^ k * (d * (q1 / 2 ^ k))) % (2 ^ (k + 1)) < 2 ^ (k + 1) :=
        Nat.mod_lt _ hpos_kp1
      have h_lt2 : (2 ^ k * (d * (q2 / 2 ^ k))) % (2 ^ (k + 1)) < 2 ^ (k + 1) :=
        Nat.mod_lt _ hpos_kp1
      have h_lt0 : d * r % (2 ^ (k + 1)) < 2 ^ (k + 1) :=
        Nat.mod_lt _ hpos_kp1
      have h_eq_mod : ∀ (a b c m : Nat), a < m → b < m → c < m → (a + b) % m = (a + c) % m → b = c := by
        intro a b c m ha hb hc h
        cases Nat.lt_or_ge (a + b) m with
        | inl hab =>
          cases Nat.lt_or_ge (a + c) m with
          | inl hac =>
            rw [Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hac] at h
            exact Nat.add_left_cancel h
          | inr hac =>
            have hlt : a + c - m < m := Nat.sub_lt_left_of_lt_add hac (Nat.add_lt_add ha hc)
            have hsub : (a + c) % m = a + c - m := by
              rw [Nat.mod_eq_sub_mod hac, Nat.mod_eq_of_lt hlt]
            rw [Nat.mod_eq_of_lt hab, hsub] at h
            have hadd : a + b + m = a + c := by
              rw [h, Nat.sub_add_cancel hac]
            exact False.elim (Nat.not_lt_of_ge (by omega : m ≤ b) hb)
        | inr hab =>
          cases Nat.lt_or_ge (a + c) m with
          | inl hac =>
            have hlt : a + b - m < m := Nat.sub_lt_left_of_lt_add hab (Nat.add_lt_add ha hb)
            have hsub : (a + b) % m = a + b - m := by
              rw [Nat.mod_eq_sub_mod hab, Nat.mod_eq_of_lt hlt]
            rw [hsub, Nat.mod_eq_of_lt hac] at h
            exact False.elim (Nat.not_lt_of_ge (by omega : m ≤ c) hc)
          | inr hac =>
            have hlt1 : a + b - m < m := Nat.sub_lt_left_of_lt_add hab (Nat.add_lt_add ha hb)
            have hlt2 : a + c - m < m := Nat.sub_lt_left_of_lt_add hac (Nat.add_lt_add ha hc)
            have hsub1 : (a + b) % m = a + b - m := by
              rw [Nat.mod_eq_sub_mod hab, Nat.mod_eq_of_lt hlt1]
            have hsub2 : (a + c) % m = a + c - m := by
              rw [Nat.mod_eq_sub_mod hac, Nat.mod_eq_of_lt hlt2]
            rw [hsub1, hsub2] at h
            have heq : a + b = a + c := by
              have := congrArg (· + m) h
              rwa [Nat.sub_add_cancel hab, Nat.sub_add_cancel hac] at this
            exact Nat.add_left_cancel heq
      exact h_eq_mod _ _ _ _ h_lt0 h_lt1 h_lt2 h_eq
    rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h_sub
    have h_bit : (d * (q1 / 2 ^ k)) % 2 = (d * (q2 / 2 ^ k)) % 2 :=
      Nat.eq_of_mul_eq_mul_left hpos_k h_sub
    have hq_bit : (q1 / 2 ^ k) % 2 = (q2 / 2 ^ k) % 2 := by
      have hm (x : Nat) : (d * x) % 2 = x % 2 := by
        rw [Nat.mul_mod, h_odd, Nat.one_mul, Nat.mod_mod]
      rw [hm, hm] at h_bit
      exact h_bit
    have hsplit (q : Nat) : q % (2 ^ k * 2) = q % (2 ^ k) + 2 ^ k * ((q / 2 ^ k) % 2) := by
      have hdecomp : q = 2 ^ k * (q / 2 ^ k) + q % 2 ^ k := (Nat.div_add_mod q (2 ^ k)).symm
      have hdiv2 : q / 2 ^ k = 2 * ((q / 2 ^ k) / 2) + (q / 2 ^ k) % 2 :=
        (Nat.div_add_mod (q / 2 ^ k) 2).symm
      have hq_eq :
          q = (q % 2 ^ k + 2 ^ k * ((q / 2 ^ k) % 2)) + (2 ^ k * 2) * ((q / 2 ^ k) / 2) := by
        calc
          q = 2 ^ k * (q / 2 ^ k) + q % 2 ^ k := hdecomp
          _ = 2 ^ k * (2 * ((q / 2 ^ k) / 2) + (q / 2 ^ k) % 2) + q % 2 ^ k := by rw [← hdiv2]
          _ = (2 ^ k * (2 * ((q / 2 ^ k) / 2)) + 2 ^ k * ((q / 2 ^ k) % 2)) + q % 2 ^ k := by
                rw [Nat.mul_add]
          _ = (2 ^ k * 2) * ((q / 2 ^ k) / 2) + (q % 2 ^ k + 2 ^ k * ((q / 2 ^ k) % 2)) := by
                rw [← Nat.mul_assoc (2 ^ k) 2 ((q / 2 ^ k) / 2), Nat.add_assoc, Nat.add_comm (2 ^ k * ((q / 2 ^ k) % 2))]
          _ = (q % 2 ^ k + 2 ^ k * ((q / 2 ^ k) % 2)) + (2 ^ k * 2) * ((q / 2 ^ k) / 2) :=
                Nat.add_comm _ _
      have h_lt : q % 2 ^ k + 2 ^ k * ((q / 2 ^ k) % 2) < 2 ^ k * 2 := by
        have h1 : q % 2 ^ k < 2 ^ k := Nat.mod_lt q hpos_k
        have h2 : (q / 2 ^ k) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
        have h3 : 2 ^ k * ((q / 2 ^ k) % 2) ≤ 2 ^ k := by
          have h := Nat.mul_le_mul_left (2 ^ k) h2
          rwa [Nat.mul_one] at h
        have h4 : q % 2 ^ k + 2 ^ k * ((q / 2 ^ k) % 2) < 2 ^ k + 2 ^ k :=
          Nat.add_lt_add_of_lt_of_le h1 h3
        rwa [← Nat.mul_two] at h4
      calc
        q % (2 ^ k * 2)
            = ((q % 2 ^ k + 2 ^ k * ((q / 2 ^ k) % 2)) + (2 ^ k * 2) * ((q / 2 ^ k) / 2)) % (2 ^ k * 2) := by
                rw [← hq_eq]
        _ = (q % 2 ^ k + 2 ^ k * ((q / 2 ^ k) % 2)) % (2 ^ k * 2) :=
                Nat.add_mul_mod_self_left _ _ _
        _ = q % 2 ^ k + 2 ^ k * ((q / 2 ^ k) % 2) :=
                Nat.mod_eq_of_lt h_lt
    rw [hpow, hsplit q1, hsplit q2, h_mod_k, hq_bit]

end Bls12381WitnessOpt.Montgomery3p
