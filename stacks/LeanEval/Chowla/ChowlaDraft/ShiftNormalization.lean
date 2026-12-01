import Mathlib
import LeanEval.Chowla.ChowlaDraft.FiniteCounting

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Normalizing shifts to monic polynomials

Translation by a polynomial of lower degree is a bijection on monic polynomials of fixed degree, and any finite family of shifts can be made simultaneously monic by a common shift.
-/

section

namespace Submission.ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F]

/-- A shift of smaller degree permutes the monic degree stratum. -/
noncomputable def monicDegreeTranslateEquiv (d : ℕ) (H : F[X]) (hH : H.degree < d) :
    {f : F[X] // f.Monic ∧ f.natDegree = d} ≃
      {f : F[X] // f.Monic ∧ f.natDegree = d} where
  toFun f := ⟨f.val + H, by
    have hlt : H.degree < f.val.degree := by
      simpa only [Polynomial.degree_eq_natDegree f.property.1.ne_zero, f.property.2] using hH
    exact ⟨f.property.1.add_of_left hlt,
      (Polynomial.natDegree_add_eq_left_of_degree_lt hlt).trans f.property.2⟩⟩
  invFun f := ⟨f.val - H, by
    have hlt : H.degree < f.val.degree := by
      simpa only [Polynomial.degree_eq_natDegree f.property.1.ne_zero, f.property.2] using hH
    refine ⟨f.property.1.sub_of_left hlt, ?_⟩
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_degree_lt]
    · exact f.property.2
    · simpa only [Polynomial.degree_neg] using hlt⟩
  left_inv f := Subtype.ext (add_sub_cancel_right f.val H)
  right_inv f := Subtype.ext (sub_add_cancel f.val H)

/-- Sums over monic polynomials of fixed degree are invariant under translation by a polynomial of lower degree. -/
lemma tsum_monicDegree_translate {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (d : ℕ) (H : F[X]) (hH : H.degree < d) (a : F[X] → E) :
    (∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d}, a (f.val + H)) =
      ∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d}, a f.val :=
  (monicDegreeTranslateEquiv d H hH).tsum_eq (fun f => a f.val)

/-- Any finite family of shifts becomes monic after one common translation. -/
lemma exists_common_monic_shift {k : ℕ} (h : Fin k → F[X]) :
    ∃ H : F[X], ∀ i, (H + h i).Monic := by
  classical
  let L := (Finset.univ.sup fun i : Fin k => (h i).natDegree) + 1
  refine ⟨Polynomial.X ^ L, fun i => Polynomial.monic_X_pow_add ?_⟩
  apply lt_of_le_of_lt (Polynomial.degree_le_natDegree)
  exact_mod_cast (Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin k => (h i).natDegree)
    (Finset.mem_univ i)))

/-- Adding a common polynomial preserves injectivity of a family. -/
lemma injective_add_common {k : ℕ} {h : Fin k → F[X]}
    (hh : Function.Injective h) (H : F[X]) : Function.Injective (fun i => H + h i) := by
  intro i j hij
  exact hh (add_left_cancel hij)

end Submission.ChowlaAndTwinPrimeOverFqT
