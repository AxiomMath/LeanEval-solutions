module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.RCF

/-!
# Block-diagonal bookkeeping: size casts and permutation similarity
-/

public section
noncomputable section
open Polynomial

namespace CFSG.LeanEval.Ore.ExcResidue

variable {K : Type} [Field K]

/-- Two block families of equal sizes with entrywise equal blocks give submatrix-related
block-diagonal matrices. -/
lemma blocks_congr {ι : Type} [Fintype ι] [DecidableEq ι] {d1 d2 : ι → ℕ}
    (M1 : ∀ i, Matrix (Fin (d1 i)) (Fin (d1 i)) K) (M2 : ∀ i, Matrix (Fin (d2 i)) (Fin (d2 i)) K)
    (h : ∀ i, d1 i = d2 i)
    (hM : ∀ i a b, M1 i a b = M2 i (Fin.cast (h i) a) (Fin.cast (h i) b)) :
    Matrix.blockDiagonal' M1 =
      (Matrix.blockDiagonal' M2).submatrix (Equiv.sigmaCongrRight fun i => finCongr (h i))
        (Equiv.sigmaCongrRight fun i => finCongr (h i)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.submatrix_apply, Equiv.sigmaCongrRight_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq, hM]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, Matrix.blockDiagonal'_apply_ne _ _ _ hij]

/-- Permutation conjugation. -/
lemma perm_conj {n : ℕ} (ρ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) K) :
    ∃ P Pi : Matrix (Fin n) (Fin n) K, P * Pi = 1 ∧ Pi * P = 1 ∧ M.submatrix ρ ρ = P * M * Pi := by
  classical
  let P : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => if ρ i = j then 1 else 0
  let Pi : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => if ρ j = i then 1 else 0
  refine ⟨P, Pi, ?_, ?_, ?_⟩
  · ext i j
    simp [P, Pi, Matrix.mul_apply, Matrix.one_apply, ρ.injective.eq_iff]
  · ext i j
    simp only [P, Pi, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_equiv ρ _ (fun k => (if k = i then (1 : K) else 0) * if k = j then 1 else 0)
      (fun _ => rfl)]
    by_cases h : i = j
    · simp [h]
    · have h2 : ¬ j = i := fun h' => h h'.symm
      simp [h, h2]
  · ext i j
    simp [P, Pi, Matrix.mul_apply]

end CFSG.LeanEval.Ore.ExcResidue
