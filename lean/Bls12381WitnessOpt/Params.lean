/-!
# BLS12-381 Curve, Pairing & Novakovic–Eagen Parameters

Pure Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`) formalization of:
1. Exact BLS12-381 seed `BLS_U = |x| = 2^16 * BLS_U0`, prime `BLS_P`, subgroup order `BLS_R`,
   cofactor `BLS_H1 = (BLS_U + 1)^2 / 3`, and 3p polynomial identity.
2. Exact 4-add factorization `BLS_U0 = 1 + 2^32 + 2^41 * (2^3 - 1) * (2^4 - 1)`.
3. Divisibility `BLS_R ∣ (BLS_P^7 - BLS_U)` (= `p^7 + x`) proved algebraically.
4. Explicit Bézout certificates for:
   - `gcd(3, BLS_R) = 1`,
   - `gcd(1 + BLS_U, BLS_R) = 1` (i.e., `gcd(1 - x, r) = 1`),
   - `gcd(BLS_P^7 - BLS_U, (BLS_P^12 - 1) / BLS_R) = 1` (Novakovic–Eagen unit cofactor `d' = 1`).
-/

namespace Bls12381WitnessOpt.Params

/-- Positive magnitude `|x| = 0xd201000000010000` of the BLS12-381 seed `x < 0`. -/
def BLS_U : Nat := 0xd201000000010000

/-- Reduced 48-bit seed `u0 = |x| / 2^16 = 0xd20100000001`. -/
def BLS_U0 : Nat := 0xd20100000001

/-- BLS12-381 scalar subgroup order `r = x^4 - x^2 + 1 = u^4 - u^2 + 1`. -/
def BLS_R : Nat :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- BLS12-381 base-field prime `p = ((x - 1)^2 * r) / 3 + x`. -/
def BLS_P : Nat :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

/-- Cofactor `h1 = (u + 1)^2 / 3 = (x - 1)^2 / 3`. -/
def BLS_H1 : Nat := 0x396c8c005555e1568c00aaab0000aaab

/-- Montgomery radix `R = 2^381`. -/
def MONT_R : Nat := 2 ^ 381

/-- `1 - x = 1 + u = 0xd201000000010001`. -/
def BLS_ONE_MINUS_X : Nat := BLS_U + 1

/-- Novakovic–Eagen exponent `λ = p^7 + x = p^7 - u`. -/
def LAMBDA_NE : Nat := BLS_P ^ 7 - BLS_U

/-- Final-exponentiation cofactor `E = (p^12 - 1) / r`. -/
def EXP_E : Nat := (BLS_P ^ 12 - 1) / BLS_R

/-- Exact inverse `K_NE = (p^7 + x)^(-1) mod E` (explicit Bézout witness). -/
def K_NE : Nat :=
  0x41dc789d906bf56a2d32d311a27eab6a200da1f8697ccc2f29c60fda7fef100b929e18330ddedaa25cd0c199468c68915777e0f29e2cb575205f59fa24dea02cbd0d3acc9b99987739b182e35d1c032f81392f0cd9f157ce40db5123b57060b407b22fa43b7c3d973815629e07767a46f1c638e81488b88f822f8ba3a58282d243f8c6528c5b078585990617a26895b3eeabcdd3754cefa9ce449d47b044ad251f168eb05c0cf4ef2372dcade7428d732fb26817bf5c3e40e37c4c62cfd0102added4af879b90da22484b934f1b34ee7ea9e5e8aacb9e659b913accf7c4b3f47f914546a1727cd610da88d54826eecaf0c263b925a4929e6cd9447ea72910a2e2512300839990af9053fdc2b437cf1f6a129e1565f909337504834ce03e3b726a5ca52ef4c7ec3c4072a4371869642c989cfd48a3f6f16021f1a77b7cbd9b8af22f886c135d15c99b33b2dcc3b2a01f14720ca04f84a07dd263c402f6732e4b1cd9c81683148909e33e250397bd40651a8c36ff958f7105a605dfd5caf8b4da90195b7ce195edadc30facd674e28dcd790bf77cd3503f7afc5ccaa0e07dffabe8748a6cc32548511e09a26b023e593209465f1b17bab05a9c188da641097dfe6c6a2684414ca652f85f67f2e7aeb8767809d07204ec654dfa660299c0a9c479ebc873c12c9edc5b2a3ccc97dc8ccdbf10baec17b9bfed31b24d9bd029e048ca4eb927a547e7aa16d60167365e174468fcd4121f085c069741239b

/-- Exact quotient `T_NE = (K_NE * (p^7 + x) - 1) / E`. -/
def T_NE : Nat :=
  0x2a14ac1a9603228b241b8194705b77d0a8144653ffdf2db8638fd608c67d29e23331dfef7e1c12d96f3caca3f621435dd368642e0e60845f7f1c182cb73a1c3935e5f7064c962f7be0eb2c32302ab62c692d7656390f235c17fc4bead9e481e997a94fa91ffc3022f7c2f85cb4bba578654560150f84084fb01041affc7027dd48ebbbdb4ef17c86470ee01ed020e1393ad6e154c9ebe626e6df5d9d2ca091b0729c8a94acf478a21bc1c8686c79ffb09751090adc408082e75e3dfd9d21d16f52c387a18ff365c062c81a292395c0360b777a278fbef451aaa23fbe89cdc81a2c65a91a3e0fe5ef50e2436e0bc3bfcd379d56565fe9ef6e1ac9751a219d8a42139366a4d8965fd484269b2953ddbfac56200a95d6db0bb823d32b4f671bda63403d1665d1941183c6ad1093ee667d03c5f23546609250400f424641d9e03f42c0037b45de9bb8c767b1be043

/-- Exact `u = 2^16 * u0`. -/
theorem bls_u_eq_shift_u0 : BLS_U = BLS_U0 * 2 ^ 16 := by
  decide

/-- Exact 4-add factorization of `u0`: `1 + 2^32 + 2^41 * (2^3 - 1) * (2^4 - 1)`. -/
theorem u0_factored :
    BLS_U0 = 1 + 2 ^ 32 + 2 ^ 41 * (2 ^ 3 - 1) * (2 ^ 4 - 1) := by
  decide

/-- Exact subgroup order formula `r = u^4 - u^2 + 1`. -/
theorem bls_r_eq_poly : BLS_R + BLS_U ^ 2 = BLS_U ^ 4 + 1 := by
  have hu : BLS_U ^ 4 = BLS_U * BLS_U * BLS_U * BLS_U := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  have hu2 : BLS_U ^ 2 = BLS_U * BLS_U := by
    simp [Nat.pow_succ]
  rw [hu, hu2]
  decide

/-- Exact base-field prime decomposition `p + u = h1 * r`. -/
theorem bls_p_add_u_eq_h1_r : BLS_P + BLS_U = BLS_H1 * BLS_R := by
  decide

/-- Exact `3 * h1 = (u + 1)^2`. -/
theorem bls_three_h1_eq : 3 * BLS_H1 = (BLS_U + 1) * (BLS_U + 1) := by
  decide

/-- Exact 5-term sparse polynomial identity for `3p`:
    `3p = u^6 + 2u^5 - 2u^3 - u + 1` (written without subtraction over `Nat`). -/
theorem three_p_poly :
    3 * BLS_P + 2 * BLS_U ^ 3 + BLS_U = BLS_U ^ 6 + 2 * BLS_U ^ 5 + 1 := by
  have h1 : 3 * BLS_P + 3 * BLS_U = (BLS_U + 1) * (BLS_U + 1) * BLS_R := by
    have := congrArg (3 * ·) bls_p_add_u_eq_h1_r
    rw [Nat.mul_add, ← Nat.mul_assoc, bls_three_h1_eq] at this
    exact this
  have h2 : BLS_R + BLS_U ^ 2 = BLS_U ^ 4 + 1 := bls_r_eq_poly
  have hr : (BLS_U + 1) * (BLS_U + 1) * (BLS_R + BLS_U ^ 2) =
            (BLS_U + 1) * (BLS_U + 1) * (BLS_U ^ 4 + 1) := congrArg _ h2
  have hpow : ∀ n : Nat, BLS_U ^ (n + 1) = BLS_U ^ n * BLS_U := Nat.pow_succ BLS_U
  rw [Nat.mul_add, ← h1] at hr
  have hexp1 : (BLS_U + 1) * (BLS_U + 1) = BLS_U ^ 2 + 2 * BLS_U + 1 := by
    rw [hpow 1, Nat.pow_one]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [hexp1] at hr
  have heq :
      (BLS_U ^ 2 + 2 * BLS_U + 1) * (BLS_U ^ 4 + 1) =
      BLS_U ^ 6 + 2 * BLS_U ^ 5 + BLS_U ^ 4 + BLS_U ^ 2 + 2 * BLS_U + 1 := by
    have h6 : BLS_U ^ 2 * BLS_U ^ 4 = BLS_U ^ 6 := (Nat.pow_add BLS_U 2 4).symm
    have h5 : BLS_U * BLS_U ^ 4 = BLS_U ^ 5 := by
      have := (Nat.pow_add BLS_U 1 4).symm
      simpa [Nat.pow_one] using this
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, h6]
    rw [Nat.mul_assoc 2 BLS_U (BLS_U ^ 4), h5]
    omega
  have heq2 :
      (BLS_U ^ 2 + 2 * BLS_U + 1) * BLS_U ^ 2 =
      BLS_U ^ 4 + 2 * BLS_U ^ 3 + BLS_U ^ 2 := by
    have h4 : BLS_U ^ 2 * BLS_U ^ 2 = BLS_U ^ 4 := (Nat.pow_add BLS_U 2 2).symm
    have h3 : BLS_U * BLS_U ^ 2 = BLS_U ^ 3 := by
      have := (Nat.pow_add BLS_U 1 2).symm
      simpa [Nat.pow_one] using this
    simp only [Nat.add_mul, Nat.one_mul, h4]
    rw [Nat.mul_assoc 2 BLS_U (BLS_U ^ 2), h3]
  rw [heq, heq2] at hr
  omega

set_option exponentiation.threshold 512 in
/-- `p < 2^381` (strictly fits in 381 wires). -/
theorem bls_p_lt_mont_r : BLS_P < MONT_R := by
  have h1 : MONT_R = 2 ^ 190 * 2 ^ 191 := by
    unfold MONT_R; rw [← Nat.pow_add]
  rw [h1]; decide

set_option exponentiation.threshold 512 in
/-- `4 * p < 2^383` (range bound of `3p`-Montgomery reduction output `S`). -/
theorem four_bls_p_lt_2pow383 : 4 * BLS_P < 2 ^ 383 := by
  have h1 : (2 : Nat) ^ 383 = 4 * MONT_R := by
    unfold MONT_R
    calc (2 : Nat) ^ 383 = 2 ^ (2 + 381) := rfl
      _ = 2 ^ 2 * 2 ^ 381 := Nat.pow_add 2 2 381
      _ = 4 * 2 ^ 381 := rfl
  rw [h1]
  have := bls_p_lt_mont_r
  omega

/-- `BLS_R > 0`. -/
theorem bls_r_pos : 0 < BLS_R := by decide

/-- `BLS_P > 0`. -/
theorem bls_p_pos : 0 < BLS_P := by decide

/-- `BLS_R` divides `p - x = p + u`. -/
theorem bls_r_div_p_sub_x : BLS_R ∣ (BLS_P + BLS_U) :=
  ⟨BLS_H1, by rw [bls_p_add_u_eq_h1_r, Nat.mul_comm]⟩

/-- `u^6 ≡ -1 (mod r)`, i.e. `(u^6 + 1) % BLS_R = 0`. -/
theorem u6_add_one_mod_r : (BLS_U ^ 6 + 1) % BLS_R = 0 := by
  have hfac : (BLS_U ^ 2 + 1) * BLS_R = BLS_U ^ 6 + 1 := by
    have h2 : BLS_R + BLS_U ^ 2 = BLS_U ^ 4 + 1 := bls_r_eq_poly
    have hmul : (BLS_U ^ 2 + 1) * (BLS_R + BLS_U ^ 2) =
                (BLS_U ^ 2 + 1) * (BLS_U ^ 4 + 1) := congrArg _ h2
    rw [Nat.mul_add] at hmul
    have hl : (BLS_U ^ 2 + 1) * BLS_U ^ 2 = BLS_U ^ 4 + BLS_U ^ 2 := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add]
    have hr : (BLS_U ^ 2 + 1) * (BLS_U ^ 4 + 1) = BLS_U ^ 6 + BLS_U ^ 4 + BLS_U ^ 2 + 1 := by
      have h6 : BLS_U ^ 2 * BLS_U ^ 4 = BLS_U ^ 6 := (Nat.pow_add BLS_U 2 4).symm
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, h6]
      omega
    rw [hl, hr] at hmul
    omega
  rw [← hfac, Nat.mul_mod_left]

/-- Induction helper: if `(a + b) % m = 0`, then `(a^n + (-b)^n) ≡ 0 (mod m)` for odd `n`. -/
private theorem pow_add_pow_mod_zero_of_add_mod (a b m : Nat) (h : (a + b) % m = 0) :
    ∀ k : Nat, (a ^ (2 * k + 1) + b ^ (2 * k + 1)) % m = 0 := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have ha : a ^ (2 * (k + 1) + 1) = a ^ (2 * k + 1) * (a * a) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, Nat.pow_add, Nat.pow_succ a 1, Nat.pow_one]
    have hb : b ^ (2 * (k + 1) + 1) = b ^ (2 * k + 1) * (b * b) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, Nat.pow_add, Nat.pow_succ b 1, Nat.pow_one]
    have hsq : a * a = (a + b) * (a - b) + b * b ∨ b * b = (a + b) * (b - a) + a * a := by
      by_cases hle : b ≤ a
      · left
        have := Nat.add_mul a b (a - b)
        have h1 : a * (a - b) + a * b = a * a := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        have h2 : b * (a - b) + b * b = b * a := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        have h3 : a * b = b * a := Nat.mul_comm a b
        omega
      · right
        have hle' : a ≤ b := Nat.le_of_not_le hle
        have := Nat.add_mul a b (b - a)
        have h1 : b * (b - a) + b * a = b * b := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle']
        have h2 : a * (b - a) + a * a = a * b := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle']
        have h3 : a * b = b * a := Nat.mul_comm a b
        omega
    rw [ha, hb]
    rcases hsq with hs | hs
    · rw [hs, Nat.mul_add, Nat.add_assoc, ← Nat.add_mul]
      rw [Nat.add_mod,
          Nat.mul_mod (a ^ (2 * k + 1)),
          Nat.mul_mod (a + b), h, Nat.zero_mul, Nat.zero_mod,
          Nat.mul_zero, Nat.zero_mod,
          Nat.mul_mod (a ^ (2 * k + 1) + b ^ (2 * k + 1)), ih, Nat.zero_mul, Nat.zero_mod]
      exact Nat.zero_mod m
    · rw [hs, Nat.mul_add, ← Nat.add_assoc, Nat.add_comm (a ^ (2 * k + 1) * (a * a)),
          Nat.add_assoc, ← Nat.add_mul]
      rw [Nat.add_mod,
          Nat.mul_mod (b ^ (2 * k + 1)),
          Nat.mul_mod (a + b), h, Nat.zero_mul, Nat.zero_mod,
          Nat.mul_zero, Nat.zero_mod,
          Nat.mul_mod (a ^ (2 * k + 1) + b ^ (2 * k + 1)),
          ih, Nat.zero_mul, Nat.zero_mod]
      exact Nat.zero_mod m

/-- Fast algebraic proof that `r ∣ (p^7 - u)` (= `p^7 + x`). -/
theorem bls_r_div_p7_plus_x : BLS_R ∣ LAMBDA_NE := by
  have hadd_mod : (BLS_P + BLS_U) % BLS_R = 0 := by
    rw [bls_p_add_u_eq_h1_r, Nat.mul_mod_left]
  have hstep : (BLS_P ^ 7 + BLS_U ^ 7) % BLS_R = 0 :=
    pow_add_pow_mod_zero_of_add_mod BLS_P BLS_U BLS_R hadd_mod 3
  have hu_lt_p7 : BLS_U ≤ BLS_P ^ 7 := by
    have h1 : BLS_U ≤ BLS_P := by decide
    have h2 : BLS_P ≤ BLS_P ^ 7 := by
      have hp1 : 1 ≤ BLS_P := by decide
      calc BLS_P = BLS_P ^ 1 := (Nat.pow_one BLS_P).symm
        _ ≤ BLS_P ^ 7 := Nat.pow_le_pow_right hp1 (by omega)
    omega
  have hdiff : LAMBDA_NE + BLS_U * (BLS_U ^ 6 + 1) = BLS_P ^ 7 + BLS_U ^ 7 := by
    unfold LAMBDA_NE
    have hu7 : BLS_U * BLS_U ^ 6 = BLS_U ^ 7 := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    rw [Nat.mul_add, hu7, Nat.mul_one]
    omega
  have hmod_u : (BLS_U * (BLS_U ^ 6 + 1)) % BLS_R = 0 := by
    rw [Nat.mul_mod, u6_add_one_mod_r, Nat.mul_zero, Nat.zero_mod]
  have hmod : LAMBDA_NE % BLS_R = 0 := by
    have := congrArg (· % BLS_R) hdiff
    rw [Nat.add_mod, hmod_u, Nat.add_zero, Nat.mod_mod, hstep] at this
    exact this
  exact Nat.dvd_of_mod_eq_zero hmod

/-- `p^12 - 1` is exactly divisible by `r`. -/
theorem bls_r_div_p12_sub_1 : BLS_R * EXP_E = BLS_P ^ 12 - 1 := by
  unfold EXP_E
  have hadd_mod : (BLS_P + BLS_U) % BLS_R = 0 := by
    rw [bls_p_add_u_eq_h1_r, Nat.mul_mod_left]
  have hmod : (BLS_P ^ 12 - 1) % BLS_R = 0 := by
    have hle : BLS_U ≤ BLS_P := by decide
    have hpu : (BLS_P ^ 2 - BLS_U ^ 2) % BLS_R = 0 := by
      have hfac : BLS_P ^ 2 - BLS_U ^ 2 = (BLS_P + BLS_U) * (BLS_P - BLS_U) := by
        have h1 : BLS_P * (BLS_P - BLS_U) + BLS_P * BLS_U = BLS_P * BLS_P := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        have h2 : BLS_U * (BLS_P - BLS_U) + BLS_U * BLS_U = BLS_U * BLS_P := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        have h3 : BLS_P * BLS_U = BLS_U * BLS_P := Nat.mul_comm _ _
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul]
        omega
      rw [hfac, Nat.mul_mod, hadd_mod, Nat.zero_mul, Nat.zero_mod]
    have hp2_mod : BLS_P ^ 2 % BLS_R = BLS_U ^ 2 % BLS_R := by
      have hle2 : BLS_U ^ 2 ≤ BLS_P ^ 2 := Nat.pow_le_pow_left hle 2
      have heq : BLS_P ^ 2 = (BLS_P ^ 2 - BLS_U ^ 2) + BLS_U ^ 2 := by omega
      rw [heq, Nat.add_mod, hpu, Nat.zero_add, Nat.mod_mod]
    have hp12_mod : BLS_P ^ 12 % BLS_R = BLS_U ^ 12 % BLS_R := by
      have hp : BLS_P ^ 12 = (BLS_P ^ 2) ^ 6 := by rw [← Nat.pow_mul]
      have hu : BLS_U ^ 12 = (BLS_U ^ 2) ^ 6 := by rw [← Nat.pow_mul]
      rw [hp, hu, Nat.pow_mod, hp2_mod, ← Nat.pow_mod]
    have hu12_mod : BLS_U ^ 12 % BLS_R = 1 := by
      have hpos : 1 ≤ BLS_U ^ 6 := Nat.one_le_pow 6 BLS_U (by decide)
      have hu12 : BLS_U ^ 12 = (BLS_U ^ 6 + 1) * (BLS_U ^ 6 - 1) + 1 := by
        have hsq : BLS_U ^ 12 = BLS_U ^ 6 * BLS_U ^ 6 := by rw [← Nat.pow_add]
        have h1 : BLS_U ^ 6 * (BLS_U ^ 6 - 1) + BLS_U ^ 6 = BLS_U ^ 6 * BLS_U ^ 6 := by
          calc BLS_U ^ 6 * (BLS_U ^ 6 - 1) + BLS_U ^ 6
              = BLS_U ^ 6 * (BLS_U ^ 6 - 1) + BLS_U ^ 6 * 1 := by rw [Nat.mul_one]
            _ = BLS_U ^ 6 * ((BLS_U ^ 6 - 1) + 1) := (Nat.mul_add _ _ _).symm
            _ = BLS_U ^ 6 * BLS_U ^ 6 := by rw [Nat.sub_add_cancel hpos]
        rw [hsq, Nat.add_mul, Nat.one_mul]
        omega
      have h1lt : 1 < BLS_R := by decide
      rw [hu12, Nat.add_mod, Nat.mul_mod, u6_add_one_mod_r, Nat.zero_mul, Nat.zero_mod,
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h1lt]
    have hp12_eq1 : BLS_P ^ 12 % BLS_R = 1 := by rw [hp12_mod, hu12_mod]
    have hp12_ge1 : 1 ≤ BLS_P ^ 12 := Nat.one_le_pow 12 BLS_P bls_p_pos
    have hsplit : BLS_P ^ 12 = (BLS_P ^ 12 - 1) + 1 := by omega
    have hrem := Nat.div_add_mod (BLS_P ^ 12) BLS_R
    rw [hp12_eq1] at hrem
    have heq2 : BLS_P ^ 12 - 1 = BLS_R * (BLS_P ^ 12 / BLS_R) := by omega
    rw [heq2, Nat.mul_mod_right]
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)

/-- Explicit Bézout certificate proving `gcd(3, BLS_R) = 1`. -/
theorem bezout_3_r :
    3 * 0x4d491a377113a8daccd13ab0066be558e27e6d5755543d54aaaaaaaa00000001 =
    1 + 2 * BLS_R := by
  decide

/-- Explicit Bézout certificate proving `gcd(1 - x, BLS_R) = 1`. -/
theorem bezout_m1_r :
    BLS_ONE_MINUS_X * 0x73eda753299d7d47a5e80b39939ed3351400480189fd0000ffff000000000001 =
    1 + BLS_U * BLS_R := by
  decide

/-- Explicit Bézout certificate proving `gcd(p^7 + x, E) = 1` (unit Novakovic–Eagen cofactor!). -/
theorem bezout_p7_plus_x_E :
    K_NE * LAMBDA_NE = 1 + T_NE * EXP_E := by
  decide

/-- Exact inverse `E_INV_R = E^(-1) mod r` (used to pull `e(alpha, beta)` and `e(L, gamma)` out of the Miller loop). -/
def E_INV_R : Nat :=
  0x36e5e6c602f0f275f8cf6397d8ec4d61834d32c2b704dbc8404c17db784326b1

/-- Exact quotient `Q_E_INV_R = (E_INV_R * E - 1) / r`. -/
def Q_E_INV_R : Nat :=
  0x16337fbd81bb795a01d8ef83f03b3d02a932b5621e5fd2651da252601097226b42d6583edb015ea043205f49e5be67c4d5049d190940467dd6786b831ce51a6b8f17d34834381e9c166231dd7b5e032abb6437821f8ddd0dc1dcb4a60805c55172e232dc5d6f41f59cc8e1f9c46a50fa54c376e7b98ad18524b44f6f1204ff5ab4059016f7f0b5cbd576f2254b2e044da2bf025049657416c320b5e64f75c5173b7a3e1ad1a189335b3ca626f7a5c0faf55c7dd4357d588f9fa2ad8a8000825e1f5d2e05bbad676dea83aa2d27d5ba9a38456740b4469ce3187b03cc97a1062af85c0ad39ca2eade0730d2de284f05237b1a3dbd58f29803b734eb04f0bb5e5ab923d7561b59d6d265ba21fe10a1a89de0091055bcb5b0ffaee6128ac684061afd5759ab1fc1be0bd786b53d24c057c6a779fb43b802a9d7d1c935798689ce1712e0daec193419112b6452bed5245cfe7d474d2ecd480b515d3ec904b8d4d4901f9c025378ca0c4f0d0b5d2419dce7ac5dff4d7ed62798e4c81a91c943ea6e5ef5926c69ed02931d54bc2ea18d74161dd9db169b73bdf4e781f96bcce5b4fdadc1570aae2b844bd7fbc8fb3fbad836e388360feac6f1c72291632c14b35c7a5f16d474c82cab291009f02f4847a2522192045673f68d85ecc9ad8fd59e6a662e2e23717da01f0d22e64a7647712b1248ffbe4593d9415320edfcfbac9653d7c8d2a571d3949e8d682e4d5ec78e269859b5b5af59d15dd348946500f

/-- Explicit Bézout certificate proving `E_INV_R * E ≡ 1 (mod r)`. -/
theorem e_inv_r_spec :
    E_INV_R * EXP_E = 1 + Q_E_INV_R * BLS_R := by
  decide

/-- Exact inverse `THREE_E_INV_R = (3 * E)^(-1) mod r` (matching `ark_bls12_381::final_exponentiation`). -/
def THREE_E_INV_R : Nat :=
  0x124ca24200fafb7ca84521329da419cb2bc46640e7ac4942c0195d492816623b

/-- Explicit Bézout certificate proving `THREE_E_INV_R * (3 * E) ≡ 1 (mod r)`. -/
theorem three_e_inv_r_spec :
    THREE_E_INV_R * (3 * EXP_E) = 1 + Q_E_INV_R * BLS_R := by
  decide

/-- Algebraic proof that `(p^6 - 1) ∣ E` (justifying torus `T_2(Fq6)` denominator cancellation). -/
theorem p6_sub_1_div_E : (BLS_P ^ 6 - 1) ∣ EXP_E := by
  have hle : BLS_U ≤ BLS_P := by decide
  have hadd_mod : (BLS_P + BLS_U) % BLS_R = 0 := by
    rw [bls_p_add_u_eq_h1_r, Nat.mul_mod_left]
  have hpu : (BLS_P ^ 2 - BLS_U ^ 2) % BLS_R = 0 := by
    have hfac : BLS_P ^ 2 - BLS_U ^ 2 = (BLS_P + BLS_U) * (BLS_P - BLS_U) := by
      have h1 : BLS_P * (BLS_P - BLS_U) + BLS_P * BLS_U = BLS_P * BLS_P := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have h2 : BLS_U * (BLS_P - BLS_U) + BLS_U * BLS_U = BLS_U * BLS_P := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have h3 : BLS_P * BLS_U = BLS_U * BLS_P := Nat.mul_comm _ _
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul]
      omega
    rw [hfac, Nat.mul_mod, hadd_mod, Nat.zero_mul, Nat.zero_mod]
  have hp2_mod : BLS_P ^ 2 % BLS_R = BLS_U ^ 2 % BLS_R := by
    have hle2 : BLS_U ^ 2 ≤ BLS_P ^ 2 := Nat.pow_le_pow_left hle 2
    have heq : BLS_P ^ 2 = (BLS_P ^ 2 - BLS_U ^ 2) + BLS_U ^ 2 := by omega
    rw [heq, Nat.add_mod, hpu, Nat.zero_add, Nat.mod_mod]
  have hp6_mod : BLS_P ^ 6 % BLS_R = BLS_U ^ 6 % BLS_R := by
    have hp : BLS_P ^ 6 = (BLS_P ^ 2) ^ 3 := by rw [← Nat.pow_mul]
    have hu : BLS_U ^ 6 = (BLS_U ^ 2) ^ 3 := by rw [← Nat.pow_mul]
    rw [hp, hu, Nat.pow_mod, hp2_mod, ← Nat.pow_mod]
  have hp6_add_mod : (BLS_P ^ 6 + 1) % BLS_R = 0 := by
    rw [Nat.add_mod, hp6_mod, ← Nat.add_mod, u6_add_one_mod_r]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hp6_add_mod
  have hpos6 : 1 ≤ BLS_P ^ 6 := Nat.one_le_pow 6 BLS_P bls_p_pos
  have hsplit : BLS_P ^ 12 - 1 = (BLS_P ^ 6 - 1) * (BLS_P ^ 6 + 1) := by
    have hsq : BLS_P ^ 12 = BLS_P ^ 6 * BLS_P ^ 6 := by rw [← Nat.pow_add]
    have h1 : (BLS_P ^ 6 - 1) * BLS_P ^ 6 + BLS_P ^ 6 = BLS_P ^ 6 * BLS_P ^ 6 := by
      rw [Nat.mul_comm (BLS_P ^ 6 - 1)]
      calc BLS_P ^ 6 * (BLS_P ^ 6 - 1) + BLS_P ^ 6
          = BLS_P ^ 6 * (BLS_P ^ 6 - 1) + BLS_P ^ 6 * 1 := by rw [Nat.mul_one]
        _ = BLS_P ^ 6 * ((BLS_P ^ 6 - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = BLS_P ^ 6 * BLS_P ^ 6 := by rw [Nat.sub_add_cancel hpos6]
    rw [hsq, Nat.mul_add (BLS_P ^ 6 - 1) (BLS_P ^ 6) 1, Nat.mul_one]
    omega
  refine ⟨q, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left bls_r_pos
  calc BLS_R * EXP_E
      = BLS_P ^ 12 - 1 := bls_r_div_p12_sub_1
    _ = (BLS_P ^ 6 - 1) * (BLS_P ^ 6 + 1) := hsplit
    _ = (BLS_P ^ 6 - 1) * (BLS_R * q) := by rw [hq]
    _ = BLS_R * ((BLS_P ^ 6 - 1) * q) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (BLS_P ^ 6 - 1) BLS_R, Nat.mul_assoc]

/-- The G1 cofactor `h1 = (x - 1)^2 / 3` is odd, so `#E(Fp)` is odd (no 2-torsion points!). -/
theorem bls_h1_odd : BLS_H1 % 2 = 1 := by
  decide

/-- The subgroup order `r` is odd, so `-1 ∉ μ_r`. -/
theorem bls_r_odd : BLS_R % 2 = 1 := by
  decide

/-- `3 ∣ h1`, so the order-3 torsion points `(0, ±2)` lie in `E(Fp)[h1]`. -/
theorem bls_h1_div_3 : BLS_H1 % 3 = 0 := by
  decide

/-- Explicit Bézout certificate proving `gcd(h1, r) = 1`. -/
theorem bezout_h1_r :
    0x73eda753299d7d44e34f0b31458fbb21d07c8ff73bf14809ec0000020005fffb * BLS_H1 =
    1 + 0x396c8c005555e154e7feaaaafffeaaa8 * BLS_R := by
  decide

/-- `p ≡ 3 (mod 4)`, so for every nonzero `x ∈ Fq*`, exactly one of `+x^(-1)` or `-x^(-1)` is a square. -/
theorem bls_p_mod_4 : BLS_P % 4 = 3 := by
  decide

end Bls12381WitnessOpt.Params
