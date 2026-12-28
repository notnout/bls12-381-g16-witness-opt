import Lake
open Lake DSL

package «bls12_381_witness_opt» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

lean_lib «Toolkit» where
  globs := #[.submodules `Toolkit]

@[default_target]
lean_lib «Bls12381WitnessOpt» where
  globs := #[.submodules `Bls12381WitnessOpt]
