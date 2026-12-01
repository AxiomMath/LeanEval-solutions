module

public import LeanEval.Ore.Lie.PSU.Small2.Cell.HermCore

/-!
# Hermitian core of the `q = 2` cell adjustment, the existence statement (piece C1c)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2

open Matrix CFSG.LeanEval.Ore.SUn.Cell

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem exists_ne_fin (hm : 2 ≤ m) (k : Fin m) : ∃ j : Fin m, j ≠ k := by
  by_cases h : k.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

theorem herm_core (hσ : ∀ x, σ (σ x) = x) (h2 : (2 : K) = 0) (hfix : ∀ x, σ x = x → x = 0 ∨ x = 1)
    (hm : 2 ≤ m) {T : Matrix (Fin m) (Fin m) K} (hT : adjM σ T = T) (hT0 : T ≠ 0) :
    ∃ R : Matrix (Fin m) (Fin m) K, adjM σ R = R ∧ (1 + R * T).det ≠ 0 ∧ ∀ b : K, R * T ≠ b • 1 := by
  have hTe : ∀ a b, σ (T a b) = T b a := fun a b => by
    have := congrFun (congrFun hT b) a
    simpa [adjM] using this
  obtain ⟨i, k, hik⟩ : ∃ i k, T i k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hT0 (by ext a b; exact hcon a b)
  have hkk : T k k = 0 ∨ T k k = 1 := hfix _ (hTe k k)
  have hki : T k i ≠ 0 := by rw [← hTe]; exact (map_ne_zero σ).2 hik
  have h11 : (1 : K) + 1 = 0 := by linear_combination h2
  have hσ1 : σ (1 : K) = 1 := map_one σ
  have hσ0 : σ (0 : K) = 0 := map_zero σ
  have herm2 : ∀ RB : Matrix (Fin 2) (Fin 2) K, (∀ a b, σ (RB a b) = RB b a) → adjM σ RB = RB := by
    intro RB h; ext a b; simpa [adjM] using h b a
  obtain ⟨j, hjk⟩ := exists_ne_fin hm k
  rcases hkk with h0 | h1
  · -- `T k k = 0`
    have hik' : i ≠ k := fun e => by subst e; exact hik h0
    refine ⟨Rblk k j !![1, 0; 0, 0], Rblk_herm hσ k j (herm2 _ (by
      intro a b; fin_cases a <;> fin_cases b <;> simp [hσ1, hσ0])), ?_, ?_⟩
    · rw [det_Rblk]
      simp [Matrix.det_fin_two, h0]
    · intro b hb
      have := congrFun (congrFun hb k) i
      rw [Rblk_mul_k hjk.symm] at this
      simp [Matrix.one_apply, hik'.symm] at this
      exact hki this
  · by_cases hc : ∃ j', j' ≠ k ∧ T k j' ≠ 0
    · obtain ⟨j', hj'k, hc⟩ := hc
      refine ⟨Rblk k j' 1, Rblk_herm hσ k j' (by simp [adjM_one]), ?_, ?_⟩
      · rw [det_Rblk]
        have hc' : T j' k = σ (T k j') := (hTe k j').symm
        have hσc : σ (T k j') ≠ 0 := (map_ne_zero σ).2 hc
        simp [Matrix.det_fin_two, h1, hc', h11]
        first | exact hc | exact ⟨hc, hσc⟩
      · intro b hb
        have := congrFun (congrFun hb k) j'
        rw [Rblk_mul_k hj'k.symm] at this
        simp [Matrix.one_apply, hj'k.symm] at this
        exact hc this
    · push Not at hc
      have hc0 : ∀ j', j' ≠ k → T j' k = 0 := fun j' hj' => by
        rw [← hTe]; simp [hc j' hj', hσ0]
      refine ⟨Rblk k j !![0, 1; 1, 1], Rblk_herm hσ k j (herm2 _ (by
        intro a b; fin_cases a <;> fin_cases b <;> simp [hσ1, hσ0])), ?_, ?_⟩
      · rw [det_Rblk]
        simp [Matrix.det_fin_two, h1, hc j hjk, hc0 j hjk]
      · intro b hb
        have := congrFun (congrFun hb j) k
        rw [Rblk_mul_j hjk.symm] at this
        simp [Matrix.one_apply, hjk, h1, hc0 j hjk] at this

end CFSG.LeanEval.Ore.SUn.Small2
