module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ChooseL

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

open scoped Classical in
theorem exists_l_large (hK : Fintype.card K = 3) {n : ℕ} (hn : 5 ≤ n)
    (A : Matrix (Fin n) (Fin n) K) (hAu : IsUnit A.det)
    (hρ : 2 ≤ (A - 1).rank) (hσ : 2 ≤ (A + 1).rank)
    (c0 r0 : Fin n → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ l : Fin n → K, l ⬝ᵥ c0 = 1 ∧ l ᵥ* (A - 1) ≠ 0 ∧ l ᵥ* (A + 1) ≠ 0 ∧
      ((A - 1).rank = 3 → l ∉ annK (A - 1)) ∧
      ((A - 1).rank = 2 → l ∉ annK (A - 1) ⊔ Submodule.span K {r0}) ∧
      ((A + 1).rank ≤ 3 → l ∉ annK (A + 1)) ∧
      ∃ u0 : Fin n → K, r0 ⬝ᵥ u0 = 1 ∧ l ⬝ᵥ u0 = 1 ∧ (l ᵥ* (A - 1)) ⬝ᵥ u0 = 0 := by
  set M : Matrix (Fin n) (Fin n) K := A - 1 with hM
  set N : Matrix (Fin n) (Fin n) K := A + 1 with hN
  set ρ := M.rank with hρdef
  set σ := N.rank with hσdef
  have hsum : n ≤ ρ + σ := rank_sum_ge hK A
  have hρn : ρ ≤ n := Matrix.rank_le_width M
  have hσn : σ ≤ n := Matrix.rank_le_width N
  have h3 := three_eq_zero hK
  have hNM : N = M - 1 := by
    have : N = M - 1 + (3 : K) • (1 : Matrix (Fin n) (Fin n) K) := by
      rw [hN, hM]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> ring
    rw [this, h3, zero_smul, add_zero]
  have hAM : A = M + 1 := by rw [hM]; abel
  have hvN : ∀ l : Fin n → K, l ᵥ* N = l ᵥ* M - l := by
    intro l; rw [hNM, Matrix.vecMul_sub, Matrix.vecMul_one]
  have hvA : ∀ l : Fin n → K, l ᵥ* A = l ᵥ* M + l := by
    intro l; conv_lhs => rw [hAM]
    rw [Matrix.vecMul_add, Matrix.vecMul_one]
  have hAunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 hAu
  have hAinj : ∀ l : Fin n → K, l ᵥ* A = 0 → l = 0 := by
    intro l hl
    have hinj := (Matrix.vecMul_injective_iff_isUnit (A := A)).2 hAunit
    apply hinj
    simpa using hl
  have hArank : A.rank = n := by simpa using Matrix.rank_of_isUnit A hAunit
  -- the sets
  set E := Finset.univ.filter fun l : Fin n → K => l ⬝ᵥ c0 = 1 with hE
  set P1 := Finset.univ.filter fun l : Fin n → K => l ᵥ* M = 0 ∧ l ⬝ᵥ c0 = 1 with hP1
  set P2 := Finset.univ.filter fun l : Fin n → K => l ᵥ* N = 0 ∧ l ⬝ᵥ c0 = 1 with hP2
  set S3 : Submodule K (Fin n → K) :=
    if ρ = 2 then annK M ⊔ Submodule.span K {r0} else if ρ = 3 then annK M else ⊥ with hS3
  set S4 : Submodule K (Fin n → K) := if σ ≤ 3 then annK N else ⊥ with hS4
  set P3 := Finset.univ.filter fun l : Fin n → K => l ∈ S3 ∧ l ⬝ᵥ c0 = 1 with hP3
  set P4 := Finset.univ.filter fun l : Fin n → K => l ∈ S4 ∧ l ⬝ᵥ c0 = 1 with hP4
  set G12 := Finset.univ.filter fun l : Fin n → K => l ∈ S12 M r0 ∧ l ⬝ᵥ c0 = 1 with hG12
  set G3 := Finset.univ.filter fun l : Fin n → K => l ᵥ* N = r0 with hG3
  set G4 := Finset.univ.filter fun l : Fin n → K => l = -r0 with hG4
  set G5 := Finset.univ.filter fun l : Fin n → K => l ᵥ* A = -r0 with hG5
  have cE : 3 ^ (n - 1) ≤ E.card := by rw [← hK]; exact card_E c0 hc
  have b1 : P1.card ≤ 3 ^ (n - ρ - 1) := by rw [← hK]; exact card_ker_section M c0
  have b2 : P2.card ≤ 3 ^ (n - σ - 1) := by rw [← hK]; exact card_ker_section N c0
  have sec9 : ∀ (S : Submodule K (Fin n → K)), finrank K S ≤ 3 →
      (Finset.univ.filter fun l : Fin n → K => l ∈ S ∧ l ⬝ᵥ c0 = 1).card ≤ 9 := by
    intro S hS
    have h := card_ann_section S c0
    rw [hK] at h
    have : 3 ^ (finrank K S - 1) ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have b3 : P3.card ≤ (if ρ ≤ 3 then 9 else 0) := by
    by_cases h2 : ρ = 2
    · have hS : S3 = annK M ⊔ Submodule.span K {r0} := by rw [hS3, if_pos h2]
      have hf : finrank K S3 ≤ 3 := by
        rw [hS]
        have := finrank_sup_span_le (annK M) r0
        have := finrank_annK_le M
        omega
      rw [if_pos (by omega)]
      exact sec9 S3 hf
    · by_cases h3' : ρ = 3
      · have hS : S3 = annK M := by rw [hS3, if_neg h2, if_pos h3']
        have hf : finrank K S3 ≤ 3 := by
          rw [hS]
          have := finrank_annK_le M
          omega
        rw [if_pos (by omega)]
        exact sec9 S3 hf
      · have hS : S3 = ⊥ := by rw [hS3, if_neg h2, if_neg h3']
        have : P3 = ∅ := by
          ext l
          simp only [hP3, Finset.mem_filter, Finset.mem_univ, true_and, hS, Submodule.mem_bot,
            Finset.notMem_empty, iff_false, not_and]
          rintro rfl
          simp
        rw [this]; simp
  have b4 : P4.card ≤ (if σ ≤ 3 then 9 else 0) := by
    by_cases h2 : σ ≤ 3
    · have hS : S4 = annK N := by rw [hS4, if_pos h2]
      have hf : finrank K S4 ≤ 3 := by
        rw [hS]
        have := finrank_annK_le N
        omega
      rw [if_pos h2]
      exact sec9 S4 hf
    · have hS : S4 = ⊥ := by rw [hS4, if_neg h2]
      have : P4 = ∅ := by
        ext l
        simp only [hP4, Finset.mem_filter, Finset.mem_univ, true_and, hS, Submodule.mem_bot,
          Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        simp
      rw [this]; simp
  have b5 : G12.card ≤ 3 ^ (n - ρ) := by
    have h : G12.card ≤ Fintype.card K ^ (finrank K (S12 M r0) - 1) :=
      card_ann_section (S12 M r0) c0
    have h2 := finrank_S12 M r0
    rw [hK] at h
    have : 3 ^ (finrank K (S12 M r0) - 1) ≤ 3 ^ (n - ρ) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have b7 : G3.card ≤ 3 ^ (n - σ) := by rw [← hK]; exact card_vecMul_fiber N r0
  have b8 : G4.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [hG4, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha, hb]
  have b9 : G5.card ≤ 1 := by
    have := card_vecMul_fiber A (-r0)
    rw [hArank, Nat.sub_self, pow_zero] at this
    exact this
  have hnum := num_ineq5 n ρ σ hn hρ hσ hρn hσn hsum
  have hbad : (P1 ∪ P2 ∪ P3 ∪ P4 ∪ G12 ∪ G3 ∪ G4 ∪ G5).card < E.card := by
    have u1 := Finset.card_union_le P1 P2
    have u2 := Finset.card_union_le (P1 ∪ P2) P3
    have u3 := Finset.card_union_le (P1 ∪ P2 ∪ P3) P4
    have u4 := Finset.card_union_le (P1 ∪ P2 ∪ P3 ∪ P4) G12
    have u5 := Finset.card_union_le (P1 ∪ P2 ∪ P3 ∪ P4 ∪ G12) G3
    have u6 := Finset.card_union_le (P1 ∪ P2 ∪ P3 ∪ P4 ∪ G12 ∪ G3) G4
    have u7 := Finset.card_union_le (P1 ∪ P2 ∪ P3 ∪ P4 ∪ G12 ∪ G3 ∪ G4) G5
    omega
  obtain ⟨l, hlE, hlbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  have hl1 : l ⬝ᵥ c0 = 1 := by simpa [hE] using hlE
  simp only [Finset.mem_union, not_or] at hlbad
  obtain ⟨⟨⟨⟨⟨⟨⟨nP1, nP2⟩, nP3⟩, nP4⟩, nG12⟩, nG3⟩, nG4⟩, nG5⟩ := hlbad
  have hP1' : l ᵥ* M ≠ 0 := fun h => nP1 (by simp [hP1, h, hl1])
  have hP2' : l ᵥ* N ≠ 0 := fun h => nP2 (by simp [hP2, h, hl1])
  have hlM : l ᵥ* M ≠ r0 := fun h => nG12 (by
    simp only [hG12, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hl1⟩
    show Matrix.vecMulLinear M l ∈ Submodule.span K {r0}
    simp [h, Submodule.mem_span_singleton_self])
  have hlM' : l ᵥ* M ≠ -r0 := fun h => nG12 (by
    simp only [hG12, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hl1⟩
    show Matrix.vecMulLinear M l ∈ Submodule.span K {r0}
    simp [h, Submodule.neg_mem_iff, Submodule.mem_span_singleton_self])
  have hlN : l ᵥ* N ≠ r0 := fun h => nG3 (by simp [hG3, h])
  have hl4 : l ≠ -r0 := fun h => nG4 (by simp [hG4, h])
  have hlA : l ᵥ* A ≠ -r0 := fun h => nG5 (by simp [hG5, h])
  have hl0 : l ≠ 0 := by
    rintro rfl; simp at hl1
  have hcons : ∃ x : Fin n → K, ∀ i, x ⬝ᵥ ![r0, l, l ᵥ* M] i = ![1, 1, 0] i := by
    apply exists_dot_eq
    intro s hs
    by_contra hne
    have hs' : s 0 • r0 + s 1 • l + s 2 • (l ᵥ* M) = 0 := by
      simpa [Fin.sum_univ_three] using hs
    have hne' : s 0 + s 1 ≠ 0 := by
      intro h; apply hne; simp [Fin.sum_univ_three, h]
    rcases consist_cases hK r0 l (l ᵥ* M) hr (s 0) (s 1) (s 2) hs' hne' with
      h | h | h | h | h | h | h | h
    · exact hl0 h
    · apply hP2'; rw [hvN, ← h]; simp
    · apply hl0; apply hAinj; rw [hvA, add_comm]; exact h
    · exact hlM h
    · exact hlM' h
    · apply hlN; rw [hvN]; exact h
    · exact hl4 h
    · apply hlA; rw [hvA, add_comm]; exact h
  obtain ⟨x, hx⟩ := hcons
  refine ⟨l, hl1, hP1', hP2', ?_, ?_, ?_, x, ?_, ?_, ?_⟩
  · intro h3'
    intro hmem
    apply nP3
    have h2 : ¬ ρ = 2 := by omega
    have hS : S3 = annK M := by rw [hS3, if_neg h2, if_pos h3']
    simp [hP3, hS, hmem, hl1]
  · intro h2 hmem
    apply nP3
    have hS : S3 = annK M ⊔ Submodule.span K {r0} := by rw [hS3, if_pos h2]
    simp [hP3, hS, hmem, hl1]
  · intro h2 hmem
    apply nP4
    have hS : S4 = annK N := by rw [hS4, if_pos h2]
    simp [hP4, hS, hmem, hl1]
  · have := hx 0; simpa [dotProduct_comm] using this
  · have := hx 1; simpa [dotProduct_comm] using this
  · have := hx 2; simpa [dotProduct_comm] using this

end CFSG.LeanEval.Ore.F3
