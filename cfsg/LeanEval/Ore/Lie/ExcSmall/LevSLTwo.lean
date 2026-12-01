module

public import LeanEval.Ore.Lie.ExcSmall.LevSLReg
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# `SL_2(K)`: a non-scalar element with trace `≠ 2` is a product of two regular unipotents
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open Matrix CFSG.LeanEval.Ore

variable {K : Type} [Field K]

/-- the cyclic basis matrix `[v | X v]` -/
def cycMat (a b c d v0 v1 : K) : Matrix (Fin 2) (Fin 2) K :=
  !![v0, a * v0 + b * v1; v1, c * v0 + d * v1]

theorem cycMat_det (a b c d v0 v1 : K) :
    (cycMat a b c d v0 v1).det = c * v0 ^ 2 + (d - a) * v0 * v1 - b * v1 ^ 2 := by
  simp [cycMat, Matrix.det_fin_two_of]; ring

theorem cycMat_conj (a b c d v0 v1 : K) (h : a * d - b * c = 1) :
    !![a, b; c, d] * cycMat a b c d v0 v1 = cycMat a b c d v0 v1 * !![0, -1; 1, a + d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycMat, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first | ring1 | linear_combination (-v0) * h | linear_combination (-v1) * h

theorem exists_cyc (a b c d : K) (hns : ¬ (b = 0 ∧ c = 0 ∧ a = d)) :
    ∃ v0 v1, (cycMat a b c d v0 v1).det ≠ 0 := by
  by_cases hc : c = 0
  · by_cases hb : b = 0
    · have : a ≠ d := fun e => hns ⟨hb, hc, e⟩
      exact ⟨1, 1, by rw [cycMat_det, hb, hc]; intro h; apply this; linear_combination -h⟩
    · exact ⟨0, 1, by rw [cycMat_det]; simpa using hb⟩
  · exact ⟨1, 0, by rw [cycMat_det]; simpa using hc⟩

theorem lowerTwo : RegUnitLower (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K) := by
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp_all

theorem upperTwo {b : K} (hb : b ≠ 0) : RegUnitUpper (!![1, b; 0, 1] : Matrix (Fin 2) (Fin 2) K) := by
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp_all

theorem two_factor (A : Matrix (Fin 2) (Fin 2) K) (hdet : A.det = 1) (hns : ∀ c : K, A ≠ c • 1)
    (ht : A.trace ≠ 2) :
    ∃ B C : Matrix (Fin 2) (Fin 2) K, IsRegUnip B ∧ IsRegUnip C ∧ A = B * C := by
  obtain ⟨a, b, c, d, hA⟩ : ∃ a b c d, A = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two A⟩
  subst hA
  have hd : a * d - b * c = 1 := by simpa [Matrix.det_fin_two_of] using hdet
  have htr : a + d ≠ 2 := by simpa [Matrix.trace_fin_two_of] using ht
  have hns' : ¬ (b = 0 ∧ c = 0 ∧ a = d) := by
    rintro ⟨hb, hc, had⟩
    apply hns a
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, had]
  obtain ⟨v0, v1, hv⟩ := exists_cyc a b c d hns'
  set e : K := a + d - 2 with he
  have he0 : e ≠ 0 := fun h => htr (by linear_combination h)
  let M : Matrix (Fin 2) (Fin 2) K := !![1, e; 1, 1 + e]
  have hMd : (1 : K) * (1 + e) - e * 1 = 1 := by ring
  have hMt : (1 : K) + (1 + e) = a + d := by rw [he]; ring
  let VA := cycMat a b c d v0 v1
  let VM := cycMat 1 e 1 (1 + e) 1 0
  have hVM : VM.det = 1 := by simp [VM, cycMat_det]
  have uA : IsUnit VA.det := isUnit_iff_ne_zero.2 hv
  have uM : IsUnit VM.det := by rw [hVM]; exact isUnit_one
  have cA := cycMat_conj a b c d v0 v1 hd
  have cM := cycMat_conj 1 e 1 (1 + e) 1 0 hMd
  rw [hMt] at cM
  set T := VA * VM⁻¹ with hT
  set Ti := VM * VA⁻¹ with hTi
  have h1 : T * Ti = 1 := by
    rw [hT, hTi]
    calc VA * VM⁻¹ * (VM * VA⁻¹) = VA * (VM⁻¹ * VM) * VA⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ uM, mul_one, Matrix.mul_nonsing_inv _ uA]
  have h2 : Ti * T = 1 := mul_eq_one_comm.1 h1
  have hCm : (!![0, -1; 1, a + d] : Matrix (Fin 2) (Fin 2) K) * VM⁻¹ = VM⁻¹ * M := by
    have : VM⁻¹ * (M * VM) * VM⁻¹ = VM⁻¹ * (VM * !![0, -1; 1, a + d]) * VM⁻¹ := by rw [cM]
    calc (!![0, -1; 1, a + d] : Matrix (Fin 2) (Fin 2) K) * VM⁻¹
        = VM⁻¹ * (VM * !![0, -1; 1, a + d]) * VM⁻¹ := by
          rw [← mul_assoc VM⁻¹ VM, Matrix.nonsing_inv_mul _ uM, one_mul]
      _ = VM⁻¹ * (M * VM) * VM⁻¹ := this.symm
      _ = VM⁻¹ * M := by
          rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ uM, mul_one]
  have hAT : !![a, b; c, d] * T = T * M := by
    rw [hT, ← mul_assoc, cA, mul_assoc, hCm, ← mul_assoc]
  have hAeq : !![a, b; c, d] = T * M * Ti := by
    calc !![a, b; c, d] = !![a, b; c, d] * (T * Ti) * 1 := by rw [h1]; simp
      _ = T * M * Ti := by rw [← mul_assoc, hAT]; simp
  have hLU : M = !![1, 0; 1, 1] * !![1, e; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨T * !![1, 0; 1, 1] * Ti, T * !![1, e; 0, 1] * Ti, F2.isRegUnip_conj T Ti h1 h2
    (isRegUnip_of_regLower (lowerTwo (K := K))), F2.isRegUnip_conj T Ti h1 h2
    (isRegUnip_of_regUpper (upperTwo he0)), ?_⟩
  rw [hAeq, hLU]
  calc T * (!![1, 0; 1, 1] * !![1, e; 0, 1]) * Ti
      = T * !![1, 0; 1, 1] * (Ti * T) * !![1, e; 0, 1] * Ti := by rw [h2, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

end CFSG.LeanEval.Ore.ExcSmall
