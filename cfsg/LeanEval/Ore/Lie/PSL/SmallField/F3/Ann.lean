module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.Count

/-!
The annihilator of a kernel: `{l | l ⬝ᵥ z = 0 for all z ∈ ker M}` is the row space of `M`
(dimension `rank M`).
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

/-- functionals vanishing on `ker M` -/
@[expose] def annK {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : Submodule K (Fin n → K) where
  carrier := {l | ∀ z, M *ᵥ z = 0 → l ⬝ᵥ z = 0}
  add_mem' := by
    intro a b ha hb z hz
    rw [add_dotProduct, ha z hz, hb z hz, add_zero]
  zero_mem' := by intro z _; simp
  smul_mem' := by
    intro c a ha z hz
    rw [smul_dotProduct, ha z hz, smul_zero]

theorem annK_le_range {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    annK M ≤ LinearMap.range (Matrix.vecMulLinear M) := by
  intro l hl
  have hl' : ∀ z, M *ᵥ z = 0 → l ⬝ᵥ z = 0 := hl
  obtain ⟨x, hx⟩ := exists_dot_eq (fun j : Fin n => fun i : Fin n => M i j) l (by
    intro s hs
    have h1 : M *ᵥ s = 0 := by
      ext i
      have := congrFun hs i
      simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using this
    have := hl' s h1
    simpa [dotProduct, mul_comm] using this)
  refine ⟨x, ?_⟩
  ext j
  have := hx j
  simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct] using this

theorem finrank_range_vecMulLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    finrank K (LinearMap.range (Matrix.vecMulLinear M)) = M.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.vecMulLinear M)
  have h2 := finrank_ker_vecMul M
  simp only [finrank_fin_fun] at h
  omega

theorem finrank_annK_le {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : finrank K (annK M) ≤ M.rank := by
  have := Submodule.finrank_mono (annK_le_range M)
  rwa [finrank_range_vecMulLinear] at this

theorem exists_ker_of_not_annK {n : ℕ} {M : Matrix (Fin n) (Fin n) K} {l : Fin n → K}
    (h : l ∉ annK M) : ∃ z, M *ᵥ z = 0 ∧ l ⬝ᵥ z ≠ 0 := by
  by_contra hno
  push Not at hno
  exact h (fun z hz => hno z hz)

end CFSG.LeanEval.Ore.F3
