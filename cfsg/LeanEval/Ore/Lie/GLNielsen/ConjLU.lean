module

public import LeanEval.Ore.Lie.PSL.Sourour
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Item 1 of `bn_nonprimary`: every invertible matrix is conjugate to `L * U` (from Sourour)
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K]

theorem exists_conj_LU {m : ℕ} (P : Matrix (Fin m) (Fin m) K) (hP : IsUnit P.det) :
    ∃ T Ti L U : Matrix (Fin m) (Fin m) K, T * Ti = 1 ∧ Ti * T = 1 ∧ T * P * Ti = L * U ∧
      (∀ i j, i < j → L i j = 0) ∧ (∀ i j, j < i → U i j = 0) ∧
      (∀ i, L i i ≠ 0) ∧ (∀ i, U i i ≠ 0) := by
  cases m with
  | zero =>
    refine ⟨1, 1, 1, 1, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; exact i.elim0
    · intro i; exact i.elim0
    · intro i; exact i.elim0
    · intro i; exact i.elim0
    · intro i; exact i.elim0
  | succ m =>
    by_cases hs : ∃ c : K, P = c • 1
    · obtain ⟨c, rfl⟩ := hs
      have hc : c ≠ 0 := by
        rintro rfl
        simp at hP
      refine ⟨1, 1, c • 1, 1, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
      · intro i j h; simp [Matrix.one_apply_ne (ne_of_lt h)]
      · intro i j h; simp [Matrix.one_apply_ne (ne_of_gt h)]
      · intro i; simp [hc]
      · intro i; simp
    · push Not at hs
      have hne : P.det ≠ 0 := hP.ne_zero
      obtain ⟨Pu, L, U, hL, hU, hLd, hUd, hA⟩ := CFSG.LeanEval.Ore.sourour (K := K) m P
        (fun i => if i = 0 then P.det else 1) (fun _ => 1)
        (fun i => by by_cases h : i = 0 <;> simp [h, hne]) (fun _ => one_ne_zero)
        (Or.inr hs) (by
          simp [Fin.prod_univ_succ])
      refine ⟨↑Pu⁻¹, ↑Pu, L, U, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · have : P = (Pu : Matrix _ _ K) * (L * U) * ((Pu⁻¹ : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ) : Matrix _ _ K) := hA
        calc ((Pu⁻¹ : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ) : Matrix _ _ K) * P * (Pu : Matrix _ _ K) = ((Pu⁻¹ : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ) : Matrix _ _ K) * ((Pu : Matrix _ _ K) * (L * U) * ((Pu⁻¹ : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ) : Matrix _ _ K)) * (Pu : Matrix _ _ K) := by rw [← this]
          _ = L * U := by simp [Matrix.mul_assoc]
      · intro i j h; exact hL h
      · intro i j h; exact hU h
      · intro i; rw [hLd]; by_cases h : i = 0 <;> simp [h, hne]
      · intro i; rw [hUd]; exact one_ne_zero

end CFSG.LeanEval.Ore.GLNielsen
