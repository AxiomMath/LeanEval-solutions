module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Counting polynomials in a short arithmetic progression

Counts the polynomials `f` with `deg (f - b) < d` and `M ∣ f - a`: there are at most `q^(d - deg M)` of them (`card_progression_ball_le`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F]

/-- Exact division lowers the strict degree cutoff by the modulus degree. -/
lemma degree_div_lt_tsub_of_dvd {M f : F[X]} (hM : M ≠ 0)
    (hfM : M ∣ f) {d : ℕ} (hf : f.degree < d) :
    (f / M).degree < (d - M.natDegree : ℕ) := by
  by_cases hz : f / M = 0
  · simp [hz]
  have heq := EuclideanDomain.mul_div_cancel' hM hfM
  have hf0 : f ≠ 0 := by
    rw [← heq]
    exact mul_ne_zero hM hz
  have hn := (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf
  have hdeg : M.natDegree + (f/M).natDegree = f.natDegree := by
    rw [← Polynomial.natDegree_mul hM hz, heq]
  apply (Polynomial.natDegree_lt_iff_degree_lt hz).mp
  omega

/-- An affine degree ball meets a residue class in at most the expected number
of polynomials. The modulus need not be squarefree or monic. -/
theorem card_progression_ball_le [Finite F] (d : ℕ) (a b M : F[X]) (hM : M ≠ 0) :
    Nat.card {f : F[X] // (f-b).degree < d ∧ M ∣ f-a} ≤
      Nat.card F ^ (d-M.natDegree) := by
  classical
  let S := {f : F[X] // (f-b).degree < d ∧ M ∣ f-a}
  let T := Polynomial.degreeLT F (d-M.natDegree)
  let : Finite T := Finite.of_equiv (Fin (d-M.natDegree) → F)
    (Polynomial.degreeLTEquiv F _).toEquiv.symm
  by_cases hs : Nonempty S
  · obtain ⟨f₀⟩ := hs
    have hdiff (f : S) : M ∣ (f : F[X]) - f₀ := by
      convert dvd_sub f.prop.2 f₀.prop.2 using 1
      abel
    have hdeg (f : S) : ((f : F[X])-f₀).degree < d := by
      have he : (f : F[X])-f₀ = ((f : F[X])-b)-((f₀ : F[X])-b) := by abel
      rw [he]
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt f.prop.1 f₀.prop.1)
    let φ : S → T := fun f => ⟨((f : F[X])-f₀)/M,
      Polynomial.mem_degreeLT.mpr (degree_div_lt_tsub_of_dvd hM (hdiff f) (hdeg f))⟩
    have hinj : Function.Injective φ := by
      intro f g hfg
      have he := congrArg (fun z : T => M*(z : F[X])) hfg
      change M*(((f : F[X])-f₀)/M) = M*(((g : F[X])-f₀)/M) at he
      rw [EuclideanDomain.mul_div_cancel' hM (hdiff f),
        EuclideanDomain.mul_div_cancel' hM (hdiff g)] at he
      exact Subtype.ext (sub_left_injective he)
    have hcard := Nat.card_le_card_of_injective φ hinj
    have ht : Nat.card T = Nat.card F^(d-M.natDegree) := by
      rw [Nat.card_congr (Polynomial.degreeLTEquiv F _).toEquiv,
        Nat.card_fun, Nat.card_fin]
    exact hcard.trans_eq ht
  · have : IsEmpty S := not_nonempty_iff.mp hs
    change Nat.card S ≤ _
    simp

end ChowlaAndTwinPrimeOverFqT
