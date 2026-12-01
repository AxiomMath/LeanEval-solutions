module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Two-ball decomposition for square roots in a progression

If a weighted difference of squares has bounded degree, the square roots lie in one of two degree balls around a reference root; two solutions in the same progression yield such a bounded difference of squares.
-/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F]

/-- If a weighted difference of squares has bounded degree, its square roots lie
in one of the two degree balls centered at the reference root and its negative.
This includes characteristic two and cutoffs below the degree of the weight. -/
theorem square_difference_two_balls {A B C : F[X]} (hA : A ≠ 0) {s : ℕ}
    (hdeg : (A*(B^2-C^2)).degree < s) :
    (B-C).degree < ((s-A.natDegree+1)/2 : ℕ) ∨
      (B+C).degree < ((s-A.natDegree+1)/2 : ℕ) := by
  by_cases hm : B-C=0
  · exact Or.inl (by simp [hm])
  by_cases hp : B+C=0
  · exact Or.inr (by simp [hp])
  have hid : A*(B^2-C^2) = A*((B-C)*(B+C)) := by ring
  rw [hid] at hdeg
  have hn := (Polynomial.natDegree_lt_iff_degree_lt
    (mul_ne_zero hA (mul_ne_zero hm hp))).mpr hdeg
  rw [Polynomial.natDegree_mul hA (mul_ne_zero hm hp),
    Polynomial.natDegree_mul hm hp] at hn
  rw [← Polynomial.natDegree_lt_iff_degree_lt hm,
    ← Polynomial.natDegree_lt_iff_degree_lt hp]
  omega

/-- Two solutions in the same progression give the bounded difference of squares
needed for the two-ball decomposition. No degree bound is imposed on a. -/
theorem square_progression_two_balls {M A a g g₀ B B₀ : F[X]}
    (hM : M ≠ 0) (hA : A ≠ 0) {d : ℕ}
    (hg : g.degree < d) (hg₀ : g₀.degree < d)
    (he : a+g*M=A*B^2) (he₀ : a+g₀*M=A*B₀^2) :
    M ∣ A*(B^2-B₀^2) ∧
      ((B-B₀).degree < ((M.natDegree+d-A.natDegree+1)/2 : ℕ) ∨
       (B+B₀).degree < ((M.natDegree+d-A.natDegree+1)/2 : ℕ)) := by
  have hid : A*(B^2-B₀^2) = (g-g₀)*M := by
    calc
      _ = A*B^2-A*B₀^2 := by ring
      _ = (a+g*M)-(a+g₀*M) := by rw [he, he₀]
      _ = _ := by ring
  have hdiff : (g-g₀).degree < d :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hg hg₀)
  have hprod : ((g-g₀)*M).degree < (M.natDegree+d : ℕ) := by
    by_cases hz : g-g₀=0
    · simp [hz]
    apply (Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hz hM)).mp
    rw [Polynomial.natDegree_mul hz hM]
    have hn := (Polynomial.natDegree_lt_iff_degree_lt hz).mpr hdiff
    omega
  constructor
  · rw [hid]
    exact dvd_mul_left _ _
  · apply square_difference_two_balls hA
    rwa [hid]

end ChowlaAndTwinPrimeOverFqT
