import Mathlib
import LeanEval.Chowla.ChallengeDeps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Elementary finite counting interfaces for the frozen polynomial norm. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F]

/-- There are exactly `|F| ^ d` monic polynomials of natural degree `d`. -/
theorem card_monic_natDegree (d : ℕ) :
    Nat.card {f : F[X] // f.Monic ∧ f.natDegree = d} = Nat.card F ^ d := by
  rw [Nat.card_congr ((Polynomial.monicEquivDegreeLT d).trans
    (Polynomial.degreeLTEquiv F d).toEquiv), Nat.card_fun, Nat.card_fin]

variable [Finite F]

/-- The fixed-degree monic stratum is a finite type. -/
instance finiteMonicNatDegree (d : ℕ) :
    Finite {f : F[X] // f.Monic ∧ f.natDegree = d} :=
  Finite.of_equiv (Fin d → F) ((Polynomial.monicEquivDegreeLT d).trans
    (Polynomial.degreeLTEquiv F d).toEquiv).symm

/-- A monic polynomial below the real norm cutoff has degree below its natural ceiling. -/
theorem natDegree_lt_ceil_of_mem_monicBounded {X : ℝ} {f : F[X]}
    (hf : f ∈ monicBounded F X) : f.natDegree < ⌈X⌉₊ := by
  let := Fintype.ofFinite F
  have hcard : 1 < Nat.card F := by
    simpa only [Nat.card_eq_fintype_card] using (Fintype.one_lt_card (α := F))
  have hnorm : ‖f‖ = (Nat.card F : ℝ) ^ f.natDegree := by
    change ((Ideal.span {f}).cardQuot : ℝ) = _
    rw [cardQuot_span_eq_pow_natDegree hf.1.ne_zero, Nat.cast_pow]
  apply Nat.lt_ceil.mpr
  calc
    (f.natDegree : ℝ) < (Nat.card F : ℝ) ^ f.natDegree := by
      exact_mod_cast (Nat.lt_pow_self hcard : f.natDegree < Nat.card F ^ f.natDegree)
    _ = ‖f‖ := hnorm.symm
    _ ≤ X := hf.2

/-- Every real norm cutoff contains only finitely many monic polynomials. -/
theorem finite_monicBounded (X : ℝ) : (monicBounded F X).Finite := by
  let : Finite (Polynomial.degreeLT F ⌈X⌉₊) :=
    Finite.of_equiv (Fin ⌈X⌉₊ → F) (Polynomial.degreeLTEquiv F ⌈X⌉₊).toEquiv.symm
  apply (Set.toFinite (Polynomial.degreeLT F ⌈X⌉₊ : Set F[X])).subset
  intro f hf
  exact Polynomial.mem_degreeLT.mpr
    ((Polynomial.natDegree_lt_iff_degree_lt hf.1.ne_zero).mp
      (natDegree_lt_ceil_of_mem_monicBounded hf))

/-- The frozen norm-bounded monic carrier is a finite type. -/
instance finiteMonicBounded (X : ℝ) : Finite (monicBounded F X) :=
  (finite_monicBounded X).to_subtype

end ChowlaAndTwinPrimeOverFqT
