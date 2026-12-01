module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverC4

/-!
# Centralizing elements of prescribed determinant, certified by an `LU` decomposition
-/

public section
noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Upper triangular (Boolean test). -/
@[expose] def upTriB {n : ℕ} (M : Matrix (Fin n) (Fin n) GF4) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    !decide ((j : ℕ) < i) || decide (M i j = 0)

lemma upTriB_spec {n : ℕ} {M : Matrix (Fin n) (Fin n) GF4} (h : upTriB M = true) :
    ∀ i j : Fin n, j < i → M i j = 0 := by
  simp only [upTriB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  intro i j hij
  rcases h i j with h1 | h1
  · exact absurd (Fin.lt_def.mp hij) h1
  · exact h1

lemma det_LU_gen {n : ℕ} {L U : Matrix (Fin n) (Fin n) GF4} (hL : lowUB L = true)
    (hU : upTriB U = true) : (L * U).det = ∏ i, U i i := by
  obtain ⟨hL1, hL2⟩ := lowUB_spec hL
  have hU1 := upTriB_spec hU
  rw [Matrix.det_mul, Matrix.det_of_lowerTriangular L (fun i j hij => hL1 i j hij),
    Matrix.det_of_upperTriangular (fun i j hij => hU1 i j hij)]
  simp [hL2]

/-- A centralizing element of prescribed determinant from an `LU` certificate. -/
lemma cent_of_LU {n : ℕ} (Sm G Gi L U : Matrix (Fin n) (Fin n) GF4) (d : GF4)
    (hG : G = L * U) (hL : lowUB L = true) (hU : upTriB U = true) (hdet : ∏ i, U i i = d)
    (h1 : G * Gi = 1) (h2 : Gi * G = 1) (h3 : G * Sm = Sm * G) :
    ∃ c Ci : Matrix (Fin n) (Fin n) GF4, c * Ci = 1 ∧ Ci * c = 1 ∧ c * Sm = Sm * c ∧ c.det = d :=
  ⟨G, Gi, h1, h2, h3, by rw [hG, det_LU_gen hL hU, hdet]⟩

end CFSG.LeanEval.Ore.ExcResidue
