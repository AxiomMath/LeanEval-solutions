module

public import CFSG.Sporadic.Fi23.Setup
public import CFSG.Sporadic.Fi23.Simple
public import LeanEval.Ore.Basic
public import LeanEval.Ore.Sporadic.Criteria
public import LeanEval.Ore.Sporadic.Fi23.BigInputs

/-! Sorried sub-statements for `Fi23` in the matrix model `J ≤ GL₂₅₃(𝔽₃)` (|J| = 4089470473293004800,
 `CFSG.Sporadic.Fi23.card_J`, with `fi23EquivJ : Fi23 ≃* J`). -/

public section

namespace CFSG.LeanEval.Ore.Fi23Core

open CFSG.Sporadic.Fi23

/-- **Fi23 via the CertKitBig certificate** (`Fi23S.Asm.fi23_ore_J`; open search inputs in `BigInputs.lean`). -/
theorem ore_J : commutatorSet J = Set.univ := Fi23S.Asm.fi23_ore_J

/-- If `J` surjects onto `G` and every element of `J` is a commutator, then so is every element of `G`. -/
theorem ore_of_surj {G : Type*} [Group G] (f : J →* G) (hf : Function.Surjective f) :
    commutatorSet G = Set.univ :=
  commutatorSet_eq_univ_of_surjective f hf ore_J

/-- Every element of the native Fi23 group is a commutator. -/
theorem ore_native : commutatorSet CFSG.Blueprint.NativeSporadic.Fi23 = Set.univ :=
  ore_of_surj (fi23EquivJ.symm : J →* _) fi23EquivJ.symm.surjective

end CFSG.LeanEval.Ore.Fi23Core
