import Toolkit.AxiomAudit
import Bls12381WitnessOpt.Params
import Bls12381WitnessOpt.Montgomery3p
import Bls12381WitnessOpt.AffineChord
import Bls12381WitnessOpt.SubgroupSoundness
import Bls12381WitnessOpt.NovakovicEagen

/-!
# Constructive Axiom Audit Gate (`Bls12381WitnessOpt.AxiomCheck`)

Enforces zero `sorry`, zero `native_decide`, zero `Classical.choice`, and zero custom axioms!
Every theorem in the formal soundness suite may depend only on `[propext, Quot.sound]`.
-/

open Lean Elab Command in
run_cmd Toolkit.AxiomAudit.assertConstructiveAxioms [
  -- Params
  ``Bls12381WitnessOpt.Params.bls_u_eq_shift_u0,
  ``Bls12381WitnessOpt.Params.u0_factored,
  ``Bls12381WitnessOpt.Params.bls_r_eq_poly,
  ``Bls12381WitnessOpt.Params.bls_p_add_u_eq_h1_r,
  ``Bls12381WitnessOpt.Params.bls_three_h1_eq,
  ``Bls12381WitnessOpt.Params.three_p_poly,
  ``Bls12381WitnessOpt.Params.bls_p_lt_mont_r,
  ``Bls12381WitnessOpt.Params.four_bls_p_lt_2pow383,
  ``Bls12381WitnessOpt.Params.bls_r_pos,
  ``Bls12381WitnessOpt.Params.bls_p_pos,
  ``Bls12381WitnessOpt.Params.bls_r_div_p_sub_x,
  ``Bls12381WitnessOpt.Params.u6_add_one_mod_r,
  ``Bls12381WitnessOpt.Params.bls_r_div_p7_plus_x,
  ``Bls12381WitnessOpt.Params.bls_r_div_p12_sub_1,
  ``Bls12381WitnessOpt.Params.bezout_3_r,
  ``Bls12381WitnessOpt.Params.bezout_m1_r,
  ``Bls12381WitnessOpt.Params.bezout_p7_plus_x_E,
  ``Bls12381WitnessOpt.Params.e_inv_r_spec,
  ``Bls12381WitnessOpt.Params.three_e_inv_r_spec,
  ``Bls12381WitnessOpt.Params.p6_sub_1_div_E,
  ``Bls12381WitnessOpt.Params.bls_h1_odd,
  ``Bls12381WitnessOpt.Params.bls_r_odd,
  ``Bls12381WitnessOpt.Params.bls_h1_div_3,
  ``Bls12381WitnessOpt.Params.bezout_h1_r,
  ``Bls12381WitnessOpt.Params.bls_p_mod_4,
  -- Montgomery3p
  ``Bls12381WitnessOpt.Montgomery3p.mont3p_congruence,
  ``Bls12381WitnessOpt.Montgomery3p.mont3p_range_bound,
  ``Bls12381WitnessOpt.Montgomery3p.reduce_step1_spec,
  ``Bls12381WitnessOpt.Montgomery3p.reduce_4p_to_p_exact,
  ``Bls12381WitnessOpt.Montgomery3p.sub_2p_preserves_lsb,
  ``Bls12381WitnessOpt.Montgomery3p.causal_q_zero_bit,
  ``Bls12381WitnessOpt.Montgomery3p.causal_q_one_bit,
  ``Bls12381WitnessOpt.Montgomery3p.causal_q_two_bits,
  ``Bls12381WitnessOpt.Montgomery3p.causal_q_one_bit_const1,
  ``Bls12381WitnessOpt.Montgomery3p.causal_q_two_bits_const1,
  ``Bls12381WitnessOpt.Montgomery3p.u0_stream_mul_exact,
  ``Bls12381WitnessOpt.Montgomery3p.witness_inv_nonzero_mod,
  ``Bls12381WitnessOpt.Montgomery3p.witness_inv_unique,
  ``Bls12381WitnessOpt.Montgomery3p.montgomery_bijection,
  ``Bls12381WitnessOpt.Montgomery3p.fq2_3square_id,
  ``Bls12381WitnessOpt.Montgomery3p.fq12_poly_w_rel,
  ``Bls12381WitnessOpt.Montgomery3p.fq12_poly_w_reduce_tower_c0_c1,
  ``Bls12381WitnessOpt.Montgomery3p.fq6_poly_v_rel,
  ``Bls12381WitnessOpt.Montgomery3p.fq6_poly_v_reduce_tower_c0_c1,
  ``Bls12381WitnessOpt.Montgomery3p.exact_z_fq12_coeff_bound,
  ``Bls12381WitnessOpt.Montgomery3p.exact_z_fq6_coeff_bound,
  ``Bls12381WitnessOpt.Montgomery3p.fq2_im_fits_763,
  ``Bls12381WitnessOpt.Montgomery3p.hi_fold_mont_equiv,
  ``Bls12381WitnessOpt.Montgomery3p.odd_div_exact_mod2n_unique,
  -- AffineChord
  ``Bls12381WitnessOpt.AffineChord.chord_slope_unique,
  ``Bls12381WitnessOpt.AffineChord.tangent_slope_unique,
  ``Bls12381WitnessOpt.AffineChord.dx_zero_forgery_prevented,
  ``Bls12381WitnessOpt.AffineChord.y_zero_forgery_prevented,
  ``Bls12381WitnessOpt.AffineChord.complete_affine_add_exceptional_slope_independent,
  ``Bls12381WitnessOpt.AffineChord.curve_scaling_iso_sound,
  ``Bls12381WitnessOpt.AffineChord.curve_scaling_chord_slope,
  ``Bls12381WitnessOpt.AffineChord.sqrt_inv_scaling_nonzero,
  ``Bls12381WitnessOpt.AffineChord.scaled_l1_l3_product_s0_zero,
  -- SubgroupSoundness
  ``Bls12381WitnessOpt.SubgroupSoundness.canonical_range_sound,
  ``Bls12381WitnessOpt.SubgroupSoundness.g1_witness_root_sound,
  ``Bls12381WitnessOpt.SubgroupSoundness.g1_witness_root_complete,
  ``Bls12381WitnessOpt.SubgroupSoundness.g2_fused_miller_subgroup_sound,
  ``Bls12381WitnessOpt.SubgroupSoundness.tate_kernel_g1_omission_soundness,
  ``Bls12381WitnessOpt.SubgroupSoundness.tate_kernel_order3_on_curve,
  ``Bls12381WitnessOpt.SubgroupSoundness.tate_kernel_order3_double_eq_neg,
  ``Bls12381WitnessOpt.SubgroupSoundness.tate_kernel_bls12_381_h1_inv,
  ``Bls12381WitnessOpt.SubgroupSoundness.g1_nonzero_not_order3,
  ``Bls12381WitnessOpt.SubgroupSoundness.tate_shift_cannot_land_on_order3,
  -- NovakovicEagen
  ``Bls12381WitnessOpt.NovakovicEagen.ne_general_soundness,
  ``Bls12381WitnessOpt.NovakovicEagen.ne_bls12_381_soundness,
  ``Bls12381WitnessOpt.NovakovicEagen.ne_bls12_381_completeness,
  ``Bls12381WitnessOpt.NovakovicEagen.ne_bls12_381_groth16_equivalence,
  ``Bls12381WitnessOpt.NovakovicEagen.ne_zero_c_forgery_blocked,
  ``Bls12381WitnessOpt.NovakovicEagen.line_rescaling_invariance,
  ``Bls12381WitnessOpt.NovakovicEagen.gt_decoupling_e_power,
  ``Bls12381WitnessOpt.NovakovicEagen.gt_decoupling_3e_power,
  ``Bls12381WitnessOpt.NovakovicEagen.torus_t2_factor_invariance,
  ``Bls12381WitnessOpt.NovakovicEagen.torus_t2_step_sound,
  ``Bls12381WitnessOpt.NovakovicEagen.symmetric_signed_window_exact,
  ``Bls12381WitnessOpt.NovakovicEagen.cube_injective_on_mu_r,
  ``Bls12381WitnessOpt.NovakovicEagen.order_two_trivial_in_mu_r
]
