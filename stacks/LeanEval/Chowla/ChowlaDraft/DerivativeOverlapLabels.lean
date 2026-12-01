module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DerivativeOverlapCount

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Divisor labels for the exceptional large-overlap derivatives. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial Classical BigOperators ChowlaAndTwinPrimeOverFqT

/-- Sum a uniform fiber bound over a finite label type. -/
theorem card_mul_le_of_fiber_bounds {A B : Type*} [Finite A] [Finite B]
    (f : A → B) {b c : ℕ} (h : ∀ y, Nat.card {x : A // f x = y} * b ≤ c) :
    Nat.card A * b ≤ Nat.card B * c := by
  let :=  Fintype.ofFinite B
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Finset.sum_mul]
  calc
    ∑ y : B, Nat.card {x : A // f x = y} * b ≤ ∑ _y : B, c := Finset.sum_le_sum (fun y _ => h y)
    _ = Nat.card B * c := by simp [Nat.card_eq_fintype_card]

variable {F : Type*} [Field F] [Finite F]

/-- Finite monic-divisor labels attached to every selected pair. -/
def overlapDivisorLabels {ι : Type*} (s : Finset (ι × ι)) (a M : ι → F[X]) :=
  ∀ ij : s, monicDivisors (derivativeCrossNumerator (a ij.val.1) (M ij.val.1)
    (a ij.val.2) (M ij.val.2))

/-- Every derivative determines a divisor label tuple, since overlap gcds divide cross numerators. -/
noncomputable def overlapDivisorLabel {ι : Type*} (s : Finset (ι × ι))
    (a M : ι → F[X]) (v : F[X]) : overlapDivisorLabels s a M := fun ij =>
  ⟨gcd (derivativeSupport (affineDerivNumerator (a ij.val.1) (M ij.val.1) v) (M ij.val.1))
      (derivativeSupport (affineDerivNumerator (a ij.val.2) (M ij.val.2) v) (M ij.val.2)),
    monic_gcd_of_left_ne_zero (monic_derivativeSupport _ _).ne_zero,
    derivativeSupport_gcd_dvd_cross _ _ _ _ _⟩

omit [Finite F] in
/-- Equality of labels forces the derivative difference to vanish modulo the overlap lcm. -/
theorem overlapDivisorLabel_eq_dvd_sub {ι : Type*} (s : Finset (ι × ι))
    (a M : ι → F[X]) {v w : F[X]} (h : overlapDivisorLabel s a M v = overlapDivisorLabel s a M w) :
    derivativeOverlapModulus s a M v ∣ v - w := by
  apply derivativeOverlapModulus_dvd_sub_of_gcd_eq
  intro ij hij
  exact congrArg Subtype.val (congrFun h ⟨ij, hij⟩)

/-- Number of large-overlap derivatives, in terms of the exact finite divisor-label count. -/
theorem card_large_derivative_overlap_mul_pow_min_le
    {p : ℕ} [Fact p.Prime] [CharP F p]
    {ι : Type*} (s : Finset (ι × ι)) (a M : ι → F[X])
    (hQ : ∀ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2) ≠ 0)
    {d : ℕ} (hd : 0 < d) (L : ℕ) :
    Nat.card {v : monicDerivativeSet F d // L ≤ (derivativeOverlapModulus s a M v.val).natDegree} *
      Nat.card F ^ min L ((d - 1) / p) ≤
        Nat.card (overlapDivisorLabels s a M) * Nat.card (monicDerivativeSet F d) := by
  let (ij : s) : Finite (monicDivisors (derivativeCrossNumerator
      (a ij.val.1) (M ij.val.1) (a ij.val.2) (M ij.val.2))) :=
    (finite_monicDivisors (hQ ij.val ij.property)).to_subtype
  let : Finite (overlapDivisorLabels s a M) := by
    unfold overlapDivisorLabels
    infer_instance
  let A := {v : monicDerivativeSet F d // L ≤ (derivativeOverlapModulus s a M v.val).natDegree}
  let f : A → overlapDivisorLabels s a M := fun v => overlapDivisorLabel s a M v.val.val
  apply card_mul_le_of_fiber_bounds f
  intro y
  by_cases hy : Nonempty {x : A // f x = y}
  · obtain ⟨w⟩ := hy
    let U := derivativeOverlapModulus s a M w.val.val.val
    let P : monicDerivativeSet F d → Prop := fun v =>
      L ≤ (derivativeOverlapModulus s a M v.val).natDegree ∧ overlapDivisorLabel s a M v.val = y
    have he : {x : A // f x = y} ≃ {v : monicDerivativeSet F d // P v} :=
      { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcount : Nat.card {v : monicDerivativeSet F d // P v} *
        Nat.card F ^ min U.natDegree ((d - 1) / p) ≤ Nat.card (monicDerivativeSet F d) := by
      apply card_monic_derivative_constraint_mul_pow_min_le
        (monic_derivativeOverlapModulus s a M _) (squarefree_derivativeOverlapModulus s a M _) hd P
      intro v x hv hx
      have hwv : overlapDivisorLabel s a M w.val.val.val = overlapDivisorLabel s a M v.val :=
        w.property.trans hv.2.symm
      have hwx : overlapDivisorLabel s a M w.val.val.val = overlapDivisorLabel s a M x.val :=
        w.property.trans hx.2.symm
      have h1 := overlapDivisorLabel_eq_dvd_sub s a M hwv
      have h2 := overlapDivisorLabel_eq_dvd_sub s a M hwx
      convert dvd_sub h2 h1 using 1
      ring
    rw [Nat.card_congr he]
    apply le_trans (Nat.mul_le_mul_left _ ?_) hcount
    exact Nat.pow_le_pow_right Nat.card_pos (min_le_min_right _ w.val.property)
  · have : IsEmpty {x : A // f x = y} := not_nonempty_iff.mp hy
    simp

omit [Finite F] in
/-- The label type has the product of the individual monic-divisor counts. -/
theorem card_overlapDivisorLabels {ι : Type*} (s : Finset (ι × ι)) (a M : ι → F[X]) :
    Nat.card (overlapDivisorLabels s a M) =
      ∏ ij : s, Nat.card (monicDivisors (derivativeCrossNumerator
        (a ij.val.1) (M ij.val.1) (a ij.val.2) (M ij.val.2))) :=
  Nat.card_pi

end ChowlaAndTwinPrimeOverFqT
