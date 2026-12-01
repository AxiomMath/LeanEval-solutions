module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitCount

/-!
Linear-algebra helpers for `split_vec3_hi`: row spaces, independence of `r0, l, l M`.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

/-- a functional vanishing on `ker X` is a row combination of `X`. -/
theorem exists_vecMul_of_ker {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (l : Fin n → K)
    (h : ∀ z, X *ᵥ z = 0 → l ⬝ᵥ z = 0) : ∃ y, y ᵥ* X = l := by
  obtain ⟨y, hy⟩ := exists_dot_eq (n := n) (m := n) (fun j i => X i j) l (by
    intro s hs
    have h1 : X *ᵥ s = 0 := by
      ext i
      have := congrFun hs i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    have := h s h1
    simpa [dotProduct, mul_comm] using this)
  refine ⟨y, ?_⟩
  ext j
  have := hy j
  simpa [Matrix.vecMul, dotProduct] using this

theorem finrank_range_vecMul {n : ℕ} (X : Matrix (Fin n) (Fin n) K) :
    finrank K (LinearMap.range (Matrix.vecMulLinear X)) = X.rank := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.vecMulLinear X)
  have h2 := finrank_ker_vecMul X
  simp only [finrank_fin_fun] at h1
  omega

theorem mem_S12_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (r0 l : Fin n → K) :
    l ∈ S12 X r0 ↔ ∃ t : K, t • r0 = l ᵥ* X := by
  simp only [S12, Submodule.mem_comap, Matrix.vecMulLinear_apply, Submodule.mem_span_singleton]

theorem indep3 {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (r0 l : Fin n → K) (hr : r0 ≠ 0)
    (h1 : l ∉ S12 1 r0) (hc : ∀ c : K, l ∉ S12 (M + c • 1) r0) :
    ∀ s0 s1 s2 : K, s0 • r0 + s1 • l + s2 • (l ᵥ* M) = 0 → s0 = 0 ∧ s1 = 0 ∧ s2 = 0 := by
  intro s0 s1 s2 h
  by_cases h2 : s2 = 0
  · subst h2
    simp only [zero_smul, add_zero] at h
    by_cases h3 : s1 = 0
    · subst h3
      simp only [zero_smul, add_zero] at h
      rcases smul_eq_zero.1 h with h4 | h4
      · exact ⟨h4, rfl, rfl⟩
      · exact absurd h4 hr
    · exfalso
      apply h1
      rw [mem_S12_iff]
      refine ⟨-(s0 / s1), ?_⟩
      rw [Matrix.vecMul_one]
      ext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      field_simp
      linear_combination -hi
  · exfalso
    apply hc (s1 / s2)
    rw [mem_S12_iff]
    refine ⟨-(s0 / s2), ?_⟩
    rw [Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one]
    ext i
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    field_simp
    linear_combination -hi


theorem finrank_S12_le {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (r0 : Fin n → K) :
    finrank K (S12 X r0) ≤ n + 1 - X.rank := by
  have := finrank_S12 X r0
  omega

open scoped Classical in
theorem exists_l3 (hK : Fintype.card K = 3) {n : ℕ} (hn : 4 ≤ n) (M : Matrix (Fin n) (Fin n) K)
    (r0 c0 : Fin n → K) (hc : c0 ≠ 0)
    (hρ : 3 ≤ M.rank) (hA : (M + 1).rank = n) (hN : 2 ≤ (M - 1).rank)
    (hcorner : 5 ≤ n ∨ 3 ≤ (M - 1).rank) :
    ∃ l : Fin n → K, l ⬝ᵥ c0 = 1 ∧ l ∉ S12 1 r0 ∧ (∀ c : K, l ∉ S12 (M + c • 1) r0) ∧
      (M.rank = 3 → l ∉ LinearMap.range (Matrix.vecMulLinear M)) ∧
      ((M - 1).rank ≤ 3 → l ∉ LinearMap.range (Matrix.vecMulLinear (M - 1))) := by
  by_contra hno0
  set S1 : Submodule K (Fin n → K) := S12 1 r0 with hS1
  set S2 : Submodule K (Fin n → K) := S12 M r0 with hS2
  set S3 : Submodule K (Fin n → K) := S12 (M + 1) r0 with hS3
  set S4 : Submodule K (Fin n → K) := S12 (M - 1) r0 with hS4
  set S5 : Submodule K (Fin n → K) :=
    if M.rank = 3 then LinearMap.range (Matrix.vecMulLinear M) else ⊥ with hS5
  set S6 : Submodule K (Fin n → K) :=
    if (M - 1).rank ≤ 3 then LinearMap.range (Matrix.vecMulLinear (M - 1)) else ⊥ with hS6
  have hno : ∀ l : Fin n → K, c0 ⬝ᵥ l = 1 →
      l ∈ S1 ∨ l ∈ S2 ∨ l ∈ S3 ∨ l ∈ S4 ∨ l ∈ S5 ∨ l ∈ S6 := by
    intro l hl
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcon
    apply hno0
    refine ⟨l, by rw [dotProduct_comm]; exact hl, c1, ?_, ?_, ?_⟩
    · intro c
      rcases hi_scalar3 hK c with rfl | rfl | rfl
      · simpa using c2
      · simpa using c3
      · have e : M + (-1 : K) • (1 : Matrix (Fin n) (Fin n) K) = M - 1 := by
          simp [sub_eq_add_neg]
        rw [e]; exact c4
    · intro h3
      rw [hS5, if_pos h3] at c5
      exact c5
    · intro h3
      rw [hS6, if_pos h3] at c6
      exact c6
  -- count
  have hLcard : 3 ^ (n - 1) ≤ (Finset.univ.filter fun l : Fin n → K => c0 ⬝ᵥ l = 1).card := by
    obtain ⟨i, hi⟩ : ∃ i, c0 i ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    have hx0 : ∀ j : Fin 1, (Pi.single i (c0 i)⁻¹ : Fin n → K) ⬝ᵥ c0 = 1 := by
      intro j
      simp [hi]
    have := card_solset_ge3 hK (fun _ : Fin 1 => c0) (fun _ => 1) _ hx0
    refine le_trans (by simpa using this) (Finset.card_le_card ?_)
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [dotProduct_comm]; exact hx
  have hsub : (Finset.univ.filter fun l : Fin n → K => c0 ⬝ᵥ l = 1) ⊆
      (Finset.univ.filter fun x : Fin n → K => x ∈ S1 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S2 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S3 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S4 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S5 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S6 ∧ c0 ⬝ᵥ x = 1) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hl ⊢
    rcases hno l hl with h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h, hl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨h, hl⟩))
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr ⟨h, hl⟩
  have hcard := Finset.card_le_card hsub
  have hu : ∀ (A B : Finset (Fin n → K)), (A ∪ B).card ≤ A.card + B.card :=
    fun A B => Finset.card_union_le A B
  have e1 := third_card hK S1 c0
  have e2 := third_card hK S2 c0
  have e3 := third_card hK S3 c0
  have e4 := third_card hK S4 c0
  have e5 := third_card hK S5 c0
  have e6 := third_card hK S6 c0
  have u2 := hu ((Finset.univ.filter fun x : Fin n → K => x ∈ S1 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S2 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S3 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S4 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S5 ∧ c0 ⬝ᵥ x = 1))
    (Finset.univ.filter fun x : Fin n → K => x ∈ S6 ∧ c0 ⬝ᵥ x = 1)
  have u3 := hu ((Finset.univ.filter fun x : Fin n → K => x ∈ S1 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S2 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S3 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S4 ∧ c0 ⬝ᵥ x = 1))
    (Finset.univ.filter fun x : Fin n → K => x ∈ S5 ∧ c0 ⬝ᵥ x = 1)
  have u4 := hu ((Finset.univ.filter fun x : Fin n → K => x ∈ S1 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S2 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S3 ∧ c0 ⬝ᵥ x = 1))
    (Finset.univ.filter fun x : Fin n → K => x ∈ S4 ∧ c0 ⬝ᵥ x = 1)
  have u5 := hu ((Finset.univ.filter fun x : Fin n → K => x ∈ S1 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin n → K => x ∈ S2 ∧ c0 ⬝ᵥ x = 1))
    (Finset.univ.filter fun x : Fin n → K => x ∈ S3 ∧ c0 ⬝ᵥ x = 1)
  have u6 := hu (Finset.univ.filter fun x : Fin n → K => x ∈ S1 ∧ c0 ⬝ᵥ x = 1)
    (Finset.univ.filter fun x : Fin n → K => x ∈ S2 ∧ c0 ⬝ᵥ x = 1)
  -- dimensions
  have d1 : finrank K S1 ≤ 1 := by
    have := finrank_S12_le (1 : Matrix (Fin n) (Fin n) K) r0
    rw [← hS1, Matrix.rank_one] at this
    simp at this
    omega
  have d2 : finrank K S2 ≤ n - 2 := by
    have := finrank_S12_le M r0; rw [← hS2] at this; omega
  have d3 : finrank K S3 ≤ 1 := by
    have := finrank_S12_le (M + 1) r0; rw [← hS3] at this; omega
  have d4 : finrank K S4 ≤ n - 1 := by
    have := finrank_S12_le (M - 1) r0; rw [← hS4] at this; omega
  have d4' : n = 4 → finrank K S4 ≤ 2 := by
    intro h4
    have := finrank_S12_le (M - 1) r0
    rw [← hS4] at this
    rcases hcorner with h | h <;> omega
  have d5 : finrank K S5 ≤ 3 := by
    by_cases h : M.rank = 3
    · rw [hS5, if_pos h, finrank_range_vecMul]; omega
    · rw [hS5, if_neg h]; simp
  have d6 : finrank K S6 ≤ 3 := by
    by_cases h : (M - 1).rank ≤ 3
    · rw [hS6, if_pos h, finrank_range_vecMul]; omega
    · rw [hS6, if_neg h]; simp
  have p1 : 3 ^ finrank K S1 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) d1
  have p3 : 3 ^ finrank K S3 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) d3
  have p5 : 3 ^ finrank K S5 ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) d5
  have p6 : 3 ^ finrank K S6 ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) d6
  have p2 : 3 ^ finrank K S2 ≤ 3 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) d2
  have p4 : 3 ^ finrank K S4 ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) d4
  have hn1 : 3 ^ n = 3 * 3 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  by_cases h4 : n = 4
  · subst h4
    have p4' := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (d4' rfl)
    have p2' : 3 ^ finrank K S2 ≤ 3 ^ 2 := p2
    norm_num at p1 p3 p5 p6 p2' p4' hLcard
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hm : 0 < 3 ^ m := by positivity
    have q2 : 3 ^ (m + 5 - 2) = 27 * 3 ^ m := by
      rw [show m + 5 - 2 = m + 3 by omega, pow_add]; norm_num; ring
    have q4 : 3 ^ (m + 5 - 1) = 81 * 3 ^ m := by
      rw [show m + 5 - 1 = m + 4 by omega, pow_add]; norm_num; ring
    have q1 : 3 ^ (m + 5 - 1) = 81 * 3 ^ m := q4
    rw [q2] at p2
    rw [q4] at p4
    rw [q1] at hLcard hn1
    norm_num at p1 p3 p5 p6
    omega

end CFSG.LeanEval.Ore.F3
