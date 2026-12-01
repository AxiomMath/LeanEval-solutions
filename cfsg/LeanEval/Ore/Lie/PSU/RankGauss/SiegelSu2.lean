module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelConj

/-!
# SU₆ Siegel cell, tower (S2): the `SU₂` core — a unitary conjugation making the last entry nonzero
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2]

/-- `[[1,0],[1,1]]`, an involution in characteristic 2 -/
@[expose] def lowUni : GL (Fin 2) K where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; 1, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, CharTwo.add_self_eq_zero]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, CharTwo.add_self_eq_zero]

theorem lowUni_mem_Un (σ : K →+* K) : (lowUni : GL (Fin 2) K) ∈ Un σ 2 := by
  have hJ : (Jn 2 : Matrix (Fin 2) (Fin 2) K) = !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Jn]
  have hadj : adjN σ (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K) = !![1, 1; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [adjN]
  show adjN σ (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K) * Jn 2 * !![1, 0; 1, 1] = Jn 2
  rw [hJ, hadj]
  simp [Matrix.mul_fin_two, CharTwo.add_self_eq_zero]

theorem lowUni_inv : (lowUni : GL (Fin 2) K)⁻¹ = lowUni := rfl

/-- **SU₂ core.** Every `M ∈ SU₂` has a unitary conjugate with nonzero last diagonal entry. -/
theorem su2_last_ne_zero (σ : K →+* K) {M : GL (Fin 2) K} (hM : M ∈ SUn σ 2) :
    ∃ c ∈ Un σ 2, ((c * M * c⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 1 ≠ 0 := by
  by_cases h : (M : Matrix (Fin 2) (Fin 2) K) 1 1 = 0
  · refine ⟨lowUni, lowUni_mem_Un σ, ?_⟩
    have hd := hM.2
    rw [Matrix.det_fin_two, h] at hd
    have h01 : (M : Matrix (Fin 2) (Fin 2) K) 0 1 ≠ 0 := by
      intro h0
      rw [h0] at hd; simp at hd
    rw [lowUni_inv]
    simp only [Units.val_mul, lowUni, Matrix.mul_apply, Fin.sum_univ_two]
    simp [h, CharTwo.add_self_eq_zero]
    exact h01
  · exact ⟨1, (Un σ 2).one_mem, by simpa using h⟩

end CFSG.LeanEval.Ore.SUn
