module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FiniteAlgebraNorm

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Surjectivity of the norm on a finite reduced algebra

For a nonzero finite reduced algebra over a finite field, the norm map to the base field is surjective on unit groups (`finiteReducedAlgebra_unitsMap_norm_surjective`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
noncomputable section

/-- The norm of any nonzero finite reduced algebra over a finite field is surjective on units. -/
theorem finiteReducedAlgebra_unitsMap_norm_surjective (F A : Type*)
    [Field F] [CommRing A] [Nontrivial A] [Algebra F A] [Finite A] [IsReduced A] :
    Function.Surjective (Units.map (Algebra.norm F (S := A))) := by
  classical
  let : ∀ i : MaximalSpectrum A, Field (A ⧸ i.asIdeal) := fun i => Ideal.Quotient.field i.asIdeal
  have : ∀ i : MaximalSpectrum A, Finite (A ⧸ i.asIdeal) := fun i =>
    Finite.of_surjective (Ideal.Quotient.mk i.asIdeal) Ideal.Quotient.mk_surjective
  let := Fintype.ofFinite (MaximalSpectrum A)
  let e := (IsArtinianRing.equivPi A).restrictScalars F
  let i : MaximalSpectrum A := Classical.arbitrary _
  intro u
  obtain ⟨v, hv⟩ := FiniteField.unitsMap_norm_surjective F (A ⧸ i.asIdeal) u
  let z : ∀ j : MaximalSpectrum A, A ⧸ j.asIdeal := Pi.mulSingle i (v : A ⧸ i.asIdeal)
  have hz : IsUnit z := by
    apply Pi.isUnit_iff.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simp [z]
    · simp [z, Pi.mulSingle_eq_of_ne hj]
  have hw : IsUnit (e.symm z) := hz.map e.symm.toRingHom
  refine ⟨hw.unit, ?_⟩
  apply Units.ext
  change Algebra.norm F (hw.unit : A) = (u : F)
  rw [hw.unit_spec]
  rw [← Algebra.norm_eq_of_algEquiv e, e.apply_symm_apply]
  change Algebra.norm F (Pi.mulSingle i (v : A ⧸ i.asIdeal) : ∀ j : MaximalSpectrum A, A ⧸ j.asIdeal) = _
  rw [norm_pi_mulSingle]
  exact congrArg Units.val hv

end
end ChowlaAndTwinPrimeOverFqT
