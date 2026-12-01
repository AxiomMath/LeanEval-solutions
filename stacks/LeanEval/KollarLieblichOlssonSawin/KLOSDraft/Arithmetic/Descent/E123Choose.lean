module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpread
public import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

set_option maxSynthPendingDepth 3

/-!
# A smooth model of a finitely generated regular extension of transcendence degree one
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Descent.E123

/-- A finitely generated extension `K'/Fb` is the fraction field of a finitely generated
`Fb`-subalgebra. -/
theorem exists_fg_subalgebra (Fb K' : Type u) [Field Fb] [Field K'] [Algebra Fb K']
    [Algebra.EssFiniteType Fb K'] :
    ∃ R : Subalgebra Fb K', Algebra.FiniteType Fb R ∧ IsFractionRing R K' := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.EssFiniteType Fb K').cond
  refine ⟨Algebra.adjoin Fb (s : Set K'), ?_, ?_⟩
  · exact Subalgebra.fg_iff_finiteType _ |>.1 (Subalgebra.fg_adjoin_finset s)
  · let R : Subalgebra Fb K' := Algebra.adjoin Fb (s : Set K')
    have hinj : Function.Injective (algebraMap R K') := Subtype.val_injective
    have h1 : Submonoid.comap (algebraMap R K') (IsUnit.submonoid K') ≤ nonZeroDivisors R := by
      intro x hx
      have hu : IsUnit (algebraMap R K' x) := hx
      refine mem_nonZeroDivisors_of_ne_zero fun h0 => ?_
      rw [h0, map_zero] at hu
      exact not_isUnit_zero hu
    have h2 : ∀ r ∈ nonZeroDivisors R, IsUnit (algebraMap R K' r) := by
      intro r hr
      refine isUnit_iff_ne_zero.2 fun h0 => ?_
      have : r = 0 := hinj (by rw [h0, map_zero])
      exact nonZeroDivisors.ne_zero hr this
    exact IsLocalization.of_le _ (nonZeroDivisors R) h1 h2

end KLOS.Descent.E123

end
