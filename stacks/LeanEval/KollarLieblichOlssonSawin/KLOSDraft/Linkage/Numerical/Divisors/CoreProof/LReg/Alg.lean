module

public import StacksFrontier.AlgebraicGeometry.PuncturedSpectrumPicard.CompleteIntersection
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import Mathlib.RingTheory.Ideal.UFD

set_option maxSynthPendingDepth 3

/-!
# Algebra for the local regular sequence (book 8.9.6)

* a system of parameters of a regular local ring is a regular sequence;
* a height-one prime of a regular local ring is principal.
-/

@[expose] public noncomputable section

open IsLocalRing

namespace KLOS.CoreProof

/-- In a regular local ring, a list of `dim R` elements generating an `𝔪`-primary ideal is a
regular sequence (Cohen–Macaulayness, Stacks 00NQ + 02JN). -/
theorem isRegular_of_radical_ofList_eq {R : Type*} [CommRing R] [IsRegularLocalRing R]
    (rs : List R) (hlen : ((rs.length : ℕ) : WithBot ℕ∞) = ringKrullDim R)
    (hrad : (Ideal.ofList rs).radical = maximalIdeal R) :
    RingTheory.Sequence.IsRegular R rs := by
  have hR : Module.IsMaximalCohenMacaulay R R :=
    (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay R).2
  have hmem : ∀ x ∈ rs, x ∈ maximalIdeal R := fun x hx => by
    rw [← hrad]
    exact Ideal.le_radical (Ideal.subset_span hx)
  refine ((Module.IsMaximalCohenMacaulay.isRegular_iff_ringKrullDim_add_length_eq_ringKrullDim
    hR rs hmem).1).mpr ?_
  have hne : Ideal.ofList rs ≠ ⊤ := by
    intro h
    rw [h, Ideal.radical_top] at hrad
    exact (maximalIdeal.isMaximal R).ne_top hrad.symm
  haveI : Nontrivial (R ⧸ Ideal.ofList rs) := Ideal.Quotient.nontrivial_iff.mpr hne
  have h0 : ringKrullDim (R ⧸ Ideal.ofList rs) = 0 := by
    rw [← ringKrullDimZero_iff_ringKrullDim_eq_zero,
      Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
    intro J hJ
    have hle : maximalIdeal R ≤ J := by
      rw [← hrad]
      exact hJ.1.1.radical_le_iff.mpr hJ.1.2
    have := (maximalIdeal.isMaximal R).eq_of_le hJ.1.1.ne_top hle
    rw [← this]
    exact maximalIdeal.isMaximal R
  rw [h0, zero_add]
  exact hlen

end KLOS.CoreProof

end
