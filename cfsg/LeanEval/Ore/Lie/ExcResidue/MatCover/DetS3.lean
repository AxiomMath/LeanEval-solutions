module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverC3

/-!
# The determinant of the Singer companion matrix
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.PolyL

namespace CFSG.LeanEval.Ore.ExcResidue.F3

/-- A literal matrix that is the companion matrix of the polynomial `fl` has determinant
`(-1)^n * fl_0`. -/
lemma det_m3Mat_comp (n : ℕ) (S : List (List ℕ)) (fl : List (ZMod 3)) (hlen : fl.length = n + 1)
    (hlast : fl.getLast? = some 1)
    (hS : ∀ i j : Fin n, m3Mat n S i j = cmEntry n (fun t => fl.getD t 0) i j) :
    (m3Mat n S).det = (-1) ^ n * fl.getD 0 0 := by
  have hne : fl ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hl1 : fl.getLast hne = 1 := by
    rw [List.getLast?_eq_getLast_of_ne_nil hne] at hlast
    exact Option.some.inj hlast
  have hnd : (toPolyL fl).natDegree = n := by
    rw [natDegree_toPolyL fl hne (by rw [hl1]; exact one_ne_zero)]; omega
  have hmonic : (toPolyL fl).Monic := by
    unfold Polynomial.Monic Polynomial.leadingCoeff
    rw [hnd, coeff_toPolyL, List.getD_eq_getElem?_getD]
    have : n < fl.length := by omega
    rw [List.getElem?_eq_getElem this]
    simp only [Option.getD_some]
    have h2 : fl[n] = fl.getLast hne := by simp [List.getLast_eq_getElem, hlen]
    rw [h2, hl1]
  have hdet := det_compMat (toPolyL fl) hmonic
  have hM : m3Mat n S = (compMat (toPolyL fl)).submatrix (finCongr hnd.symm) (finCongr hnd.symm) := by
    ext i j
    rw [hS i j, Matrix.submatrix_apply, compMat_eq_cmEntry]
    simp only [finCongr_apply, Fin.val_cast, hnd]
    congr 1
    funext t
    rw [coeff_toPolyL]
  rw [hM, Matrix.det_submatrix_equiv_self, hdet, hnd, coeff_toPolyL]


lemma ne_neg_one_of_one_or_not_center {n : ℕ} (hn : 0 < n)
    (A : Matrix.SpecialLinearGroup (Fin n) (ZMod 3))
    (hA : A = 1 ∨ A ∉ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) (ZMod 3))) :
    (A : Matrix (Fin n) (Fin n) (ZMod 3)) ≠ -1 := by
  intro h
  rcases hA with rfl | hA
  · have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
    revert this; decide
  · apply hA
    rw [Subgroup.mem_center_iff]
    intro B
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, h]
    simp

lemma ne_neg_one_of_odd (A : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3)) :
    (A : Matrix (Fin 7) (Fin 7) (ZMod 3)) ≠ -1 := by
  intro h
  have := A.2
  rw [h, Matrix.det_neg, Matrix.det_one] at this
  revert this; decide

end CFSG.LeanEval.Ore.ExcResidue.F3
