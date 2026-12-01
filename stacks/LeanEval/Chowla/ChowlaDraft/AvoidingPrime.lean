import Mathlib
import LeanEval.Chowla.ChowlaDraft.FiniteCounting

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Monic irreducibles avoiding a fixed polynomial

For a fixed nonzero polynomial `Q` over a (finite) field there are monic irreducibles of arbitrarily large degree not dividing `Q`.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F]

/-- A fixed nonzero polynomial can always be avoided by a monic irreducible.
Its degree is bounded in terms of the fixed polynomial alone. -/
theorem exists_monic_irreducible_not_dvd {Q : F[X]} (hQ : Q ≠ 0) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ ¬P∣Q ∧ P.natDegree ≤ Q.natDegree+1 := by
  have hdeg : (Polynomial.X*Q+1).natDegree = Q.natDegree+1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_mul hQ]
    simp only [Polynomial.natDegree_one, Polynomial.natDegree_X_mul hQ]
    omega
  have hu : ¬IsUnit (Polynomial.X*Q+1) := by
    intro h
    have hn := Polynomial.natDegree_eq_zero_of_isUnit h
    omega
  have hz : Polynomial.X*Q+1 ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  obtain ⟨P, hP, hi, hdiv⟩ := Polynomial.exists_monic_irreducible_factor _ hu
  refine ⟨P, hP, hi, ?_, ?_⟩
  · intro hd
    have hprod : P ∣ Polynomial.X*Q := dvd_mul_of_dvd_right hd _
    have hone : P ∣ (1 : F[X]) := (dvd_add_right hprod).mp hdiv
    exact hi.not_isUnit (isUnit_of_dvd_one hone)
  · simpa only [hdeg] using Polynomial.natDegree_le_of_dvd hdiv hz

/-- Over a finite field, an avoiding prime can be chosen with arbitrarily large
degree. Its choice may depend on the requested lower degree bound. -/
theorem exists_large_monic_irreducible_not_dvd [Finite F] {Q : F[X]}
    (hQ : Q ≠ 0) (L : ℕ) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ ¬P∣Q ∧ L< P.natDegree := by
  classical
  let A := (i : Fin (L+1)) × {f : F[X] // f.Monic ∧ f.natDegree=i}
  let : Fintype A := Fintype.ofFinite A
  let U : F[X] := ∏ a : A, (a.2 : F[X])
  have hU : U ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun a _ => a.2.prop.1.ne_zero)
  obtain ⟨P, hP, hi, havoid, _⟩ := exists_monic_irreducible_not_dvd (mul_ne_zero hQ hU)
  refine ⟨P, hP, hi, ?_, ?_⟩
  · intro hd
    exact havoid (dvd_mul_of_dvd_left hd U)
  · by_contra hn
    have hdeg : P.natDegree < L+1 := by omega
    let aP : A := ⟨⟨P.natDegree, hdeg⟩, ⟨P, hP, rfl⟩⟩
    have hd : P ∣ U := Finset.dvd_prod_of_mem (fun a : A => (a.2 : F[X]))
      (Finset.mem_univ aP)
    exact havoid (dvd_mul_of_dvd_right hd Q)

end ChowlaAndTwinPrimeOverFqT
