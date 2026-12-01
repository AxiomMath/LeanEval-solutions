module

public import Mathlib.RingTheory.Algebraic.Integral

set_option maxSynthPendingDepth 3

/-!
# Rank equals degree of fraction fields

Part of leaf 1 of the splitting argument. For a module-finite, faithful extension of domains
`A → B` with fraction fields `K ⊆ L`, the rank of `B` over `A` equals the field degree `[L : K]`.

## Main results
* `KLOS.Split.L1.finrank_eq_finrank_fractionRing` : `Module.finrank A B = Module.finrank K L`.
-/

@[expose] public noncomputable section

namespace KLOS.Split.L1

open nonZeroDivisors

theorem finrank_eq_finrank_fractionRing {A B K L : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L] :
    Module.finrank A B = Module.finrank K L := by
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L := by
    infer_instance
  have hlm : IsLocalizedModule A⁰ (IsScalarTower.toAlgHom A B L).toLinearMap :=
    (isLocalizedModule_iff_isLocalization (R := A) (S := A⁰) (A := B) (Aₛ := L)).mpr hloc
  have h1 : Module.finrank A L = Module.finrank A B :=
    IsLocalizedModule.finrank_eq A⁰ (IsScalarTower.toAlgHom A B L).toLinearMap le_rfl
  rw [← h1]
  exact (IsFractionRing.finrank_right_eq A K L).symm

end KLOS.Split.L1
