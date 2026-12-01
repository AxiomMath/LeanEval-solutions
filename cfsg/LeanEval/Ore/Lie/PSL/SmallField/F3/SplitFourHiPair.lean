module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitFourHiAux
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitLarge

/-!
`n = 4`, `rank (A - 1) ≥ 3`: from an admissible pair `(u, l)` to the splitting.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

theorem exists_ker_of_not_range {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (l : Fin n → K)
    (h : l ∉ LinearMap.range (Matrix.vecMulLinear X)) : ∃ z, X *ᵥ z = 0 ∧ l ⬝ᵥ z ≠ 0 := by
  by_contra hno
  push Not at hno
  apply h
  obtain ⟨y, hy⟩ := exists_vecMul_of_ker X l (fun z hz => hno z hz)
  exact ⟨y, by simpa using hy⟩

theorem split_exists3_of_pair (k : ℕ)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hA : GoodZ A)
    (c0 r0 u l : Fin (k + 2) → K)
    (hlu : l ⬝ᵥ u = 1) (hru : r0 ⬝ᵥ u = 1) (hlc : l ⬝ᵥ c0 = 1)
    (hMu : (A - 1) *ᵥ u ≠ 0) (hlMu : l ⬝ᵥ ((A - 1) *ᵥ u) = 0) (hlM : l ᵥ* (A - 1) ≠ 0)
    (hcM : 4 ≤ (A - 1).rank ∨ ((A - 1).rank = 3 ∧ ∃ z, (A - 1) *ᵥ z = 0 ∧ l ⬝ᵥ z ≠ 0) ∨
      ((A - 1).rank = 2 ∧ (∃ z, (A - 1) *ᵥ z = 0 ∧ l ⬝ᵥ z ≠ 0) ∧ ∀ y, (A - 1) *ᵥ y ≠ A *ᵥ u))
    (hcP : 4 ≤ (A + 1).rank ∨ ((A + 1).rank = 3 ∧ ∃ z, (A + 1) *ᵥ z = 0 ∧ l ⬝ᵥ z ≠ 0) ∨
      ((A + 1).rank = 2 ∧ (∃ z, (A + 1) *ᵥ z = 0 ∧ l ⬝ᵥ z ≠ 0) ∧ ∀ y, (A + 1) *ᵥ y ≠ A *ᵥ u)) :
    ∃ (T Ti : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (r c : Fin (k + 1) → K)
      (D' : Matrix (Fin (k + 1)) (Fin (k + 1)) K),
      T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = rblk 1 r c (D' + vecMulVec c r) ∧
      (T *ᵥ c0) 0 = 1 ∧ (r0 ᵥ* Ti) 0 = 1 ∧ c ≠ 0 ∧ r ≠ 0 ∧ GoodZ D' := by
  have hex : ∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0 := by
    have : ∃ y, (l ᵥ* (A - 1)) ⬝ᵥ y ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hlM
      ext i
      simpa using hno (Pi.single i 1)
    obtain ⟨y, hy⟩ := this
    refine ⟨y - (l ⬝ᵥ y) • u, ?_, ?_⟩
    · rw [dotProduct_sub, dotProduct_smul, hlu]; simp
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, hlMu,
        smul_zero, sub_zero, Matrix.dotProduct_mulVec]
      exact hy
  exact split_of_vec3 k A hA.1 c0 r0 u l hlu hru hlc hMu hlMu hex
    (Or.inl (hM_of_case A u l hlu hcM)) (Or.inl (hP_of_case A u l hlu hcP))

end CFSG.LeanEval.Ore.F3
