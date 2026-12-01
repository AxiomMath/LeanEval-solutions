module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ChooseU
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitKer

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

theorem eq_zero_of_rank_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (h : M.rank = 0) : M = 0 := by
  have h0 : LinearMap.range M.mulVecLin = ⊥ := by
    rw [← Submodule.finrank_eq_zero]; exact h
  ext i j
  have : M.mulVecLin (Pi.single j 1) = 0 := by
    have := LinearMap.range_eq_bot.1 h0
    exact congrFun (congrArg DFunLike.coe this) _
  have := congrFun this i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using this

theorem rank_ge_two_of_good (k : ℕ) (hk : 2 ≤ k) (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K)
    (hA : GoodZ A) : 2 ≤ (A - 1).rank ∧ 2 ≤ (A + 1).rank := by
  obtain ⟨_, h1, h2, h3, h4⟩ := hA
  have hn : 3 < k + 2 := by omega
  constructor
  · by_contra h
    have : (A - 1).rank = 0 := by omega
    have := eq_zero_of_rank_zero _ this
    exact h3 hn (sub_eq_zero.1 this)
  · by_contra h
    have : (A + 1).rank = 0 := by omega
    have := eq_zero_of_rank_zero _ this
    exact h4 hn (eq_neg_of_add_eq_zero_left this)

theorem split_vec_large (hK : Fintype.card K = 3) (k : ℕ) (hk : 3 ≤ k)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hA : GoodZ A)
    (c0 r0 : Fin (k + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ u l : Fin (k + 2) → K, l ⬝ᵥ u = 1 ∧ r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ c0 = 1 ∧
      (A - 1) *ᵥ u ≠ 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ u) = 0 ∧
      (∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0) ∧
      (∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧
        ∀ s t : K, s • dlt A u l x1 + t • dlt A u l x2 = 0 → s = 0 ∧ t = 0) ∧
      (∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧
        ∀ s t : K, s • dltP A u l x1 + t • dltP A u l x2 = 0 → s = 0 ∧ t = 0) := by
  have hn : 5 ≤ k + 2 := by omega
  obtain ⟨hρ, hσ⟩ := rank_ge_two_of_good k (by omega) A hA
  have hAu : IsUnit A.det := by rw [hA.1]; exact isUnit_one
  obtain ⟨l, hlc, hlM, hlN, hl3, hl2, hlσ, u0, hu1, hu2, hu3⟩ :=
    exists_l_large hK hn A hAu hρ hσ c0 r0 hc hr
  obtain ⟨u, hru, hlu, hlMu, hMu, hMy, hNy⟩ :=
    exists_u_large hK hn A hρ hσ r0 l hl2 u0 hu1 hu2 hu3
  refine ⟨u, l, hlu, hru, hlc, hMu, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.dotProduct_mulVec]; exact hlMu
  · have : ∃ y, (l ᵥ* (A - 1)) ⬝ᵥ y ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hlM
      ext i
      simpa using hno (Pi.single i 1)
    obtain ⟨y, hy⟩ := this
    refine ⟨y - (l ⬝ᵥ y) • u, ?_, ?_⟩
    · rw [dotProduct_sub, dotProduct_smul, hlu]; simp
    · rw [Matrix.dotProduct_mulVec, dotProduct_sub, dotProduct_smul, hlMu]
      simpa using hy
  · apply hM_of_case A u l hlu
    by_cases h4 : 4 ≤ (A - 1).rank
    · exact Or.inl h4
    · by_cases h3 : (A - 1).rank = 3
      · right; left
        exact ⟨h3, exists_ker_of_not_annK (hl3 h3)⟩
      · have h2 : (A - 1).rank = 2 := by omega
        right; right
        refine ⟨h2, exists_ker_of_not_annK ?_, hMy h2⟩
        intro hm
        exact hl2 h2 (Submodule.mem_sup_left hm)
  · apply hP_of_case A u l hlu
    by_cases h4 : 4 ≤ (A + 1).rank
    · exact Or.inl h4
    · by_cases h3 : (A + 1).rank = 3
      · right; left
        exact ⟨h3, exists_ker_of_not_annK (hlσ (by omega))⟩
      · have h2 : (A + 1).rank = 2 := by omega
        right; right
        exact ⟨h2, exists_ker_of_not_annK (hlσ (by omega)), hNy h2⟩

theorem split_exists3_large (hK : Fintype.card K = 3) (k : ℕ) (hk : 3 ≤ k)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hA : GoodZ A)
    (c0 r0 : Fin (k + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ (T Ti : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (r c : Fin (k + 1) → K)
      (D' : Matrix (Fin (k + 1)) (Fin (k + 1)) K),
      T * Ti = 1 ∧ Ti * T = 1 ∧ T * A * Ti = rblk 1 r c (D' + vecMulVec c r) ∧
      (T *ᵥ c0) 0 = 1 ∧ (r0 ᵥ* Ti) 0 = 1 ∧ c ≠ 0 ∧ r ≠ 0 ∧ GoodZ D' := by
  obtain ⟨u, l, h1, h2, h3, h4, h5, h6, h7, h8⟩ := split_vec_large hK k hk A hA c0 r0 hc hr
  exact split_of_vec3 k A hA.1 c0 r0 u l h1 h2 h3 h4 h5 h6 (Or.inl h7) (Or.inl h8)

end CFSG.LeanEval.Ore.F3
