module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.ArithDefs

set_option maxSynthPendingDepth 3

/-!
# Existence of a model of a number field

For a number field `K'`, the ring `𝓞 K'[1/2] ⊆ K'` is a model: a normal finitely generated
`ℤ`-algebra with `2` invertible and fraction field `K'`.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak.Model

open NumberField

variable (K' : Type*) [Field K'] [NumberField K']

lemma two_mem : Submonoid.powers (2 : 𝓞 K') ≤ nonZeroDivisors (𝓞 K') :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num)

/-- `𝓞 K'[1/2]` as a subalgebra of `K'` over `𝓞 K'`. -/
def locAlg : Subalgebra (𝓞 K') K' :=
  Localization.subalgebra.ofField K' (Submonoid.powers (2 : 𝓞 K')) (two_mem K')

instance : IsLocalization (Submonoid.powers (2 : 𝓞 K')) (locAlg K') :=
  Localization.subalgebra.isLocalization_ofField K' _ _

instance : IsLocalization.Away (2 : 𝓞 K') (locAlg K') :=
  inferInstanceAs (IsLocalization (Submonoid.powers (2 : 𝓞 K')) (locAlg K'))

end KLOS.MordellWeil.Weak.Model

namespace KLOS.MordellWeil.Weak

theorem exists_model_aux (K' : Type*) [Field K'] [NumberField K'] :
    ∃ R : Subalgebra ℤ K', IsModel R := by
  open NumberField Model in
  refine ⟨(locAlg K').restrictScalars ℤ, ?_⟩
  haveI : IsIntegrallyClosed (locAlg K') :=
    isIntegrallyClosed_of_isLocalization (locAlg K') (Submonoid.powers (2 : 𝓞 K')) (two_mem K')
  haveI : IsFractionRing (locAlg K') K' :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Submonoid.powers (2 : 𝓞 K')) (locAlg K') K'
  haveI : Algebra.FiniteType (𝓞 K') (locAlg K') :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (2 : 𝓞 K')) (locAlg K')
  haveI : Algebra.FiniteType ℤ (locAlg K') := Algebra.FiniteType.trans (S := 𝓞 K') inferInstance inferInstance
  have h2 : IsUnit (algebraMap (𝓞 K') (locAlg K') 2) :=
    IsLocalization.map_units (locAlg K') (⟨2, Submonoid.mem_powers _⟩ : Submonoid.powers (2 : 𝓞 K'))
  exact @IsModel.mk _ _ _ ‹_› ‹_› ‹_› (by rw [map_ofNat] at h2; exact h2)

end KLOS.MordellWeil.Weak

end
