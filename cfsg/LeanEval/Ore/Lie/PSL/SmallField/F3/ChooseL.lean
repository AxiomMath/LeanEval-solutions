module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.Ann
public import LeanEval.Ore.Lie.PSL.SmallField.F3.Num
public import LeanEval.Ore.Lie.PSL.SmallField.F3.Consist
public import LeanEval.Ore.Lie.PSL.SmallField.SplitDlt

/-!
Choice of the functional `l` for `q = 3`, `n ≥ 6`, by counting.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

theorem finrank_sup_span_le {n : ℕ} (S : Submodule K (Fin n → K)) (r : Fin n → K) :
    finrank K (S ⊔ Submodule.span K {r} : Submodule K (Fin n → K)) ≤ finrank K S + 1 := by
  have h1 := Submodule.finrank_add_le_finrank_add_finrank S (Submodule.span K {r})
  have h2 : finrank K (Submodule.span K {r}) ≤ 1 := by
    simpa using finrank_span_le_card (R := K) ({r} : Set (Fin n → K))
  omega

section cnt

open scoped Classical

theorem card_E {n : ℕ} (c0 : Fin n → K) (hc : c0 ≠ 0) :
    Fintype.card K ^ (n - 1) ≤ (Finset.univ.filter fun l : Fin n → K => l ⬝ᵥ c0 = 1).card := by
  obtain ⟨j, hj⟩ : ∃ j, c0 j ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  have hu : c0 ⬝ᵥ (Pi.single j (c0 j)⁻¹ : Fin n → K) = 1 := by
    simp [dotProduct_single, hj]
  have hk := finrank_dot_ker c0 _ hu
  have := card_fiber_ge (dotLin c0) 1 (Pi.single j (c0 j)⁻¹) hu
  have e : (Finset.univ.filter fun l : Fin n → K => l ⬝ᵥ c0 = 1) =
      (Finset.univ.filter fun l : Fin n → K => dotLin c0 l = 1) := by
    ext l; rw [Finset.mem_filter, Finset.mem_filter]; simp [dotLin, dotProduct_comm]
  rw [e]
  have h2 : finrank K (LinearMap.ker (dotLin c0)) = n - 1 := by omega
  rwa [h2] at this

theorem card_ker_section {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (c0 : Fin n → K) :
    (Finset.univ.filter fun l : Fin n → K => l ᵥ* X = 0 ∧ l ⬝ᵥ c0 = 1).card ≤
      Fintype.card K ^ (n - X.rank - 1) := by
  have h := card_section_le (LinearMap.ker (Matrix.vecMulLinear X)) (dotLin c0)
  have hk := finrank_ker_vecMul X
  have e : (Finset.univ.filter fun l : Fin n → K => l ᵥ* X = 0 ∧ l ⬝ᵥ c0 = 1) =
      (Finset.univ.filter fun l : Fin n → K =>
        l ∈ LinearMap.ker (Matrix.vecMulLinear X) ∧ dotLin c0 l = 1) := by
    ext l; rw [Finset.mem_filter, Finset.mem_filter]; simp [dotLin, dotProduct_comm]
  rw [e]
  refine h.trans (Nat.pow_le_pow_right Fintype.card_pos ?_)
  omega

theorem card_vecMul_fiber {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (w : Fin n → K) :
    (Finset.univ.filter fun l : Fin n → K => l ᵥ* X = w).card ≤
      Fintype.card K ^ (n - X.rank) := by
  have h := card_fiber_le (Matrix.vecMulLinear X) w
  have hk := finrank_ker_vecMul X
  have e : (n - X.rank) = finrank K (LinearMap.ker (Matrix.vecMulLinear X)) := by omega
  rw [e]
  have e2 : (Finset.univ.filter fun l : Fin n → K => l ᵥ* X = w) =
      (Finset.univ.filter fun l : Fin n → K => Matrix.vecMulLinear X l = w) := by
    ext l; rw [Finset.mem_filter, Finset.mem_filter]; simp
  rw [e2]; convert h

theorem card_ann_section {n : ℕ} (S : Submodule K (Fin n → K)) (c0 : Fin n → K) :
    (Finset.univ.filter fun l : Fin n → K => l ∈ S ∧ l ⬝ᵥ c0 = 1).card ≤
      Fintype.card K ^ (finrank K S - 1) := by
  have h := card_section_le S (dotLin c0)
  have e : (Finset.univ.filter fun l : Fin n → K => l ∈ S ∧ l ⬝ᵥ c0 = 1) =
      (Finset.univ.filter fun l : Fin n → K => l ∈ S ∧ dotLin c0 l = 1) := by
    ext l; rw [Finset.mem_filter, Finset.mem_filter]; simp [dotLin, dotProduct_comm]
  rw [e]; exact h

theorem rank_sum_ge (hK : Fintype.card K = 3) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    n ≤ (A - 1).rank + (A + 1).rank := by
  have h1 := finrank_ker_mulVec (A - 1)
  have h2 := finrank_ker_mulVec (A + 1)
  have hinf : LinearMap.ker (A - 1).mulVecLin ⊓ LinearMap.ker (A + 1).mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have e1 : (A - 1) *ᵥ z = 0 := hz.1
    have e2 : (A + 1) *ᵥ z = 0 := hz.2
    have : (2 : K) • z = 0 := by
      have : (A + 1) *ᵥ z - (A - 1) *ᵥ z = (2 : K) • z := by
        rw [← Matrix.sub_mulVec]
        have : A + 1 - (A - 1) = (2 : K) • (1 : Matrix (Fin n) (Fin n) K) := by
          ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> ring
        rw [this, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← this, e1, e2, sub_zero]
    have h2z : (2 : K) ≠ 0 := two_ne_zero3 hK
    rcases smul_eq_zero.1 this with h | h
    · exact absurd h h2z
    · simpa using h
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (A - 1).mulVecLin)
    (LinearMap.ker (A + 1).mulVecLin)
  rw [hinf] at h3
  have h4 := Submodule.finrank_le (LinearMap.ker (A - 1).mulVecLin ⊔ LinearMap.ker (A + 1).mulVecLin)
  simp only [finrank_bot, finrank_fin_fun] at h3 h4
  omega

end cnt

end CFSG.LeanEval.Ore.F3
