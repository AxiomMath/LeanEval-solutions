module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# A field finitely generated over `ℚ` is finite over a purely transcendental subfield
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS

theorem exists_finite_fractionRing_mvPolynomial_aux (K k : Type*) [Field K] [Field k]
    [Algebra K k] (h : Algebra.EssFiniteType K k) :
    ∃ (n : ℕ) (F : Subfield k), Nonempty (F ≃+* FractionRing (MvPolynomial (Fin n) K)) ∧
      Module.Finite F k := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K k
  haveI : Finite s := finite_of_isTranscendenceBasis hs
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  have hx : IsTranscendenceBasis K (((↑) : s → k) ∘ e.symm) := hs.comp_equiv e.symm
  let F := IntermediateField.adjoin K (Set.range (((↑) : s → k) ∘ e.symm))
  refine ⟨n, F.toSubfield, ⟨hx.1.aevalEquivField.toRingEquiv.symm⟩, ?_⟩
  have : Module.Finite F k := by
    haveI : Algebra.EssFiniteType F k := Algebra.EssFiniteType.of_comp K F k
    haveI := hx.isAlgebraic_field
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact this

end KLOS

end
