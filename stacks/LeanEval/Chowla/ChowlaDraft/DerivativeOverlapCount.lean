module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DerivativeOverlap
public import LeanEval.Chowla.ChowlaDraft.MonicDerivativeDistribution

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Counting fixed overlap classes of distinct monic-degree derivatives. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial Classical ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F] [Finite F]
  {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Any condition forcing a single residue class inherits Proposition 4.1. -/
theorem card_monic_derivative_constraint_mul_pow_min_le
    {M : F[X]} (hM : M.Monic) (hsq : Squarefree M) {d : ℕ} (hd : 0 < d)
    (P : monicDerivativeSet F d → Prop)
    (hunique : ∀ v w, P v → P w → M ∣ v.val - w.val) :
    Nat.card {v : monicDerivativeSet F d // P v} *
      Nat.card F ^ min M.natDegree ((d - 1) / p) ≤ Nat.card (monicDerivativeSet F d) := by
  by_cases h : Nonempty {v : monicDerivativeSet F d // P v}
  · obtain ⟨w⟩ := h
    let π := Ideal.Quotient.mk (Ideal.span {M})
    let f : {v : monicDerivativeSet F d // P v} →
        {v : monicDerivativeSet F d // π v.val = π w.val.val} := fun v =>
      ⟨v.val, Ideal.Quotient.eq.mpr
        (Ideal.mem_span_singleton.mpr (hunique v.val w.val v.property w.property))⟩
    have hf : Function.Injective f := by
      intro v u h
      apply Subtype.ext
      exact congrArg (fun z : {v : monicDerivativeSet F d // π v.val = π w.val.val} => z.val) h
    exact (Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective f hf)).trans
      (card_monic_derivative_residue_fiber_mul_pow_min_le hM hsq hd (π w.val.val))
  · have : IsEmpty {v : monicDerivativeSet F d // P v} := not_nonempty_iff.mp h
    simp

/-- Finite coprime linear constraints give the lcm saving in the derivative image. -/
theorem card_monic_derivative_linear_constraints_mul_pow_min_le
    {ι : Type*} (s : Finset ι) (G C B : ι → F[X])
    (hsq : ∀ i ∈ s, Squarefree (G i))
    (hcop : ∀ i ∈ s, IsCoprime (G i) (C i))
    {d : ℕ} (hd : 0 < d) :
    Nat.card {v : monicDerivativeSet F d // ∀ i ∈ s, G i ∣ C i * v.val + B i} *
      Nat.card F ^ min (s.lcm G).natDegree ((d - 1) / p) ≤
        Nat.card (monicDerivativeSet F d) := by
  apply card_monic_derivative_constraint_mul_pow_min_le
    (monic_finset_lcm s G (fun i hi => (hsq i hi).ne_zero))
    (squarefree_finset_lcm s G hsq) hd
  intro v w hv hw
  exact finset_lcm_dvd_sub_of_linear_congruences s G C B hcop hv hw

/-- A fixed realized overlap tuple has the saving supplied by its overlap-modulus degree. -/
theorem card_monic_derivative_overlap_class_mul_pow_min_le
    {ι : Type*} (s : Finset (ι × ι)) (a M : ι → F[X]) (w : F[X])
    {d : ℕ} (hd : 0 < d) :
    Nat.card {v : monicDerivativeSet F d // ∀ ij ∈ s,
      gcd (derivativeSupport (affineDerivNumerator (a ij.1) (M ij.1) v.val) (M ij.1))
          (derivativeSupport (affineDerivNumerator (a ij.2) (M ij.2) v.val) (M ij.2)) =
      gcd (derivativeSupport (affineDerivNumerator (a ij.1) (M ij.1) w) (M ij.1))
          (derivativeSupport (affineDerivNumerator (a ij.2) (M ij.2) w) (M ij.2))} *
      Nat.card F ^ min (derivativeOverlapModulus s a M w).natDegree ((d - 1) / p) ≤
        Nat.card (monicDerivativeSet F d) := by
  apply card_monic_derivative_constraint_mul_pow_min_le
    (monic_derivativeOverlapModulus s a M w)
    (squarefree_derivativeOverlapModulus s a M w) hd
  intro v x hv hx
  have hvw := derivativeOverlapModulus_dvd_sub_of_gcd_eq s a M w v.val
    (fun ij hij => (hv ij hij).symm)
  have hxw := derivativeOverlapModulus_dvd_sub_of_gcd_eq s a M w x.val
    (fun ij hij => (hx ij hij).symm)
  convert dvd_sub hxw hvw using 1
  ring

end ChowlaAndTwinPrimeOverFqT
