module

public import LeanEval.Ore.Lie.GLCore.Split2Greedy
public import LeanEval.Ore.Lie.GLCore.Split2RegB

/-!
# split_two: choosing a vector with `r0 ⬝ x ≠ 0` outside a union of subspaces and one coset
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

/-- `x ↦ r0 ⬝ᵥ x` as a linear map. -/
@[expose] def s2_dotL {N : ℕ} (r0 : Fin N → K) : (Fin N → K) →ₗ[K] K where
  toFun := fun x => r0 ⬝ᵥ x
  map_add' := fun x y => dotProduct_add r0 x y
  map_smul' := fun c x => by simp [dotProduct_smul]

theorem ncard_inter_hyper_le [Finite K] (hK : Nat.card K = 2) {N : ℕ} (r0 : Fin N → K)
    (S : Submodule K (Fin N → K)) (d : ℕ) (hS : finrank K S ≤ d) :
    ({x | x ∈ S ∧ r0 ⬝ᵥ x ≠ 0} : Set (Fin N → K)).ncard ≤ 2 ^ (d - 1) := by
  by_cases h : ∃ s ∈ S, r0 ⬝ᵥ s ≠ 0
  · obtain ⟨s₀, hs₀, hs₀r⟩ := h
    have hlt : S ⊓ LinearMap.ker (s2_dotL r0) < S := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro heq
      have : s₀ ∈ S ⊓ LinearMap.ker (s2_dotL r0) := by rw [heq]; exact hs₀
      exact hs₀r this.2
    have hfr : finrank K ↥(S ⊓ LinearMap.ker (s2_dotL r0)) < finrank K S := Submodule.finrank_lt_finrank_of_lt hlt
    have : AffLE (K := K) ({x | x ∈ S ∧ r0 ⬝ᵥ x ≠ 0} : Set (Fin N → K)) (d - 1) := by
      refine ⟨s₀, S ⊓ LinearMap.ker (s2_dotL r0), by omega, ?_⟩
      rintro x ⟨hxS, hxr⟩
      refine ⟨S.sub_mem hxS hs₀, ?_⟩
      show r0 ⬝ᵥ (x - s₀) = 0
      rw [dotProduct_sub]
      rcases card_two_cases hK (r0 ⬝ᵥ x) with h1 | h1
      · exact absurd h1 hxr
      rcases card_two_cases hK (r0 ⬝ᵥ s₀) with h2 | h2
      · exact absurd h2 hs₀r
      rw [h1, h2, sub_self]
    exact this.ncard_le hK
  · push Not at h
    have : ({x | x ∈ S ∧ r0 ⬝ᵥ x ≠ 0} : Set (Fin N → K)) = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hx => h x hx
    rw [this]; simp

theorem exists_x1 [Finite K] (hK : Nat.card K = 2) {N : ℕ} (hN : 1 ≤ N)
    (A : Matrix (Fin N) (Fin N) K) (r0 c0 : Fin N → K) (hr : r0 ≠ 0)
    (W' Q : Submodule K (Fin N → K)) (k a dq : ℕ)
    (hS2 : finrank K (W'.comap (Tl A)) ≤ k + a) (hQ : finrank K Q ≤ dq)
    (hker : finrank K (LinearMap.ker (Tl A)) ≤ k)
    (hlt : 2 ^ (k + a - 1) + 2 ^ (dq - 1) + 2 ^ k < 2 ^ (N - 1)) :
    ∃ x, r0 ⬝ᵥ x ≠ 0 ∧ x ∉ W'.comap (Tl A) ∧ Tl A x ≠ c0 ∧ x ∉ Q := by
  classical
  let S : Fin 4 → Set (Fin N → K) := ![{x | x ∈ W'.comap (Tl A) ∧ r0 ⬝ᵥ x ≠ 0},
    {x | x ∈ Q ∧ r0 ⬝ᵥ x ≠ 0}, {x | Tl A x = c0}, {x | r0 ⬝ᵥ x = 0}]
  have h2N : 2 ^ (N - 1) * 2 = 2 ^ N := by rw [← pow_succ]; congr 1; omega
  have hbd : ∑ i, (S i).ncard < Nat.card (Fin N → K) := by
    rw [natCard_vec hK]
    have b0 := ncard_inter_hyper_le hK r0 (W'.comap (Tl A)) (k + a) hS2
    have b1 := ncard_inter_hyper_le hK r0 Q dq hQ
    have b2 : ({x | Tl A x = c0} : Set (Fin N → K)).ncard ≤ 2 ^ k := by
      by_cases hne : ({x | Tl A x = c0} : Set (Fin N → K)).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have : AffLE (K := K) ({x | Tl A x = c0} : Set (Fin N → K)) k := by
          refine ⟨x₀, LinearMap.ker (Tl A), hker, fun s hs => ?_⟩
          show Tl A (s - x₀) = 0
          rw [map_sub, show Tl A s = c0 from hs, show Tl A x₀ = c0 from hx₀, sub_self]
        exact this.ncard_le hK
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
    have b3 := ncard_dot_zero_le hK r0 hr
    rw [Fin.sum_univ_four]
    simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one]
    show _ + _ + _ + ({x | r0 ⬝ᵥ x = 0} : Set (Fin N → K)).ncard < _
    show _ + _ + ({x | Tl A x = c0} : Set (Fin N → K)).ncard + _ < _
    omega
  obtain ⟨x, hx⟩ := exists_not_mem_of_sum_lt S hbd
  have x3 : ¬ r0 ⬝ᵥ x = 0 := fun h => hx 3 h
  have x0 : x ∉ W'.comap (Tl A) := fun h => hx 0 ⟨h, x3⟩
  have x1 : x ∉ Q := fun h => hx 1 ⟨h, x3⟩
  have x2 : Tl A x ≠ c0 := fun h => hx 2 h
  exact ⟨x, x3, x0, x2, x1⟩

end CFSG.LeanEval.Ore.GLCore
