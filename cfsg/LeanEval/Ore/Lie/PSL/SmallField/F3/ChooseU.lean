module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ChooseL2

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

open scoped Classical in
theorem card_U_ge {n : ℕ} (r0 l lm u0 : Fin n → K) (h1 : r0 ⬝ᵥ u0 = 1) (h2 : l ⬝ᵥ u0 = 1)
    (h3 : lm ⬝ᵥ u0 = 0) :
    Fintype.card K ^ (n - 3) ≤
      (Finset.univ.filter fun u : Fin n → K => r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ u = 1 ∧ lm ⬝ᵥ u = 0).card := by
  set f : (Fin n → K) →ₗ[K] (Fin 3 → K) := (Matrix.of ![r0, l, lm]).mulVecLin with hf
  have hfu : ∀ u, f u = ![r0 ⬝ᵥ u, l ⬝ᵥ u, lm ⬝ᵥ u] := by
    intro u; ext i; fin_cases i <;> simp [hf, Matrix.mulVec]
  have h := card_fiber_ge f ![1, 1, 0] u0 (by rw [hfu, h1, h2, h3])
  have hr := LinearMap.finrank_range_add_finrank_ker f
  have hr3 : finrank K (LinearMap.range f) ≤ 3 := by
    have := Submodule.finrank_le (LinearMap.range f)
    simpa using this
  simp only [finrank_fin_fun] at hr
  have e : (Finset.univ.filter fun u : Fin n → K => f u = ![1, 1, 0]) =
      (Finset.univ.filter fun u : Fin n → K => r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ u = 1 ∧ lm ⬝ᵥ u = 0) := by
    ext u
    rw [Finset.mem_filter, Finset.mem_filter, hfu]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h
      have a0 := congrFun h 0
      have a1 := congrFun h 1
      have a2 := congrFun h 2
      simp at a0 a1 a2
      exact ⟨a0, a1, a2⟩
    · rintro ⟨a0, a1, a2⟩
      ext i; fin_cases i <;> simp [a0, a1, a2]
  have h' : Fintype.card K ^ (n - 3) ≤
      (Finset.univ.filter fun u : Fin n → K => f u = ![1, 1, 0]).card := by
    calc Fintype.card K ^ (n - 3) ≤ Fintype.card K ^ finrank K (LinearMap.ker f) :=
          Nat.pow_le_pow_right Fintype.card_pos (by omega)
      _ ≤ _ := by convert h
  rw [← e]; exact h'

theorem num_u (n : ℕ) (hn : 6 ≤ n) : 3 ^ (n - 4) + 9 < 3 ^ (n - 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
  have a1 : 3 ^ (j + 6 - 4) = 9 * 3 ^ j := by
    rw [show j + 6 - 4 = j + 2 by omega, pow_add]; norm_num; ring
  have a2 : 3 ^ (j + 6 - 3) = 27 * 3 ^ j := by
    rw [show j + 6 - 3 = j + 3 by omega, pow_add]; norm_num; ring
  have : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
  rw [a1, a2]; omega

open scoped Classical in
theorem exists_u_large (hK : Fintype.card K = 3) {n : ℕ} (hn : 5 ≤ n)
    (A : Matrix (Fin n) (Fin n) K)
    (hρ : 2 ≤ (A - 1).rank) (hσ : 2 ≤ (A + 1).rank) (r0 l : Fin n → K)
    (hl2 : (A - 1).rank = 2 → l ∉ annK (A - 1) ⊔ Submodule.span K {r0})
    (u0 : Fin n → K) (h1 : r0 ⬝ᵥ u0 = 1) (h2 : l ⬝ᵥ u0 = 1)
    (h3 : (l ᵥ* (A - 1)) ⬝ᵥ u0 = 0) :
    ∃ u : Fin n → K, r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ u = 1 ∧ (l ᵥ* (A - 1)) ⬝ᵥ u = 0 ∧
      (A - 1) *ᵥ u ≠ 0 ∧ ((A - 1).rank = 2 → ∀ y, (A - 1) *ᵥ y ≠ A *ᵥ u) ∧
      ((A + 1).rank = 2 → ∀ y, (A + 1) *ᵥ y ≠ A *ᵥ u) := by
  set M : Matrix (Fin n) (Fin n) K := A - 1 with hM
  set N : Matrix (Fin n) (Fin n) K := A + 1 with hN
  set ρ := M.rank with hρdef
  set σ := N.rank with hσdef
  have hsum : n ≤ ρ + σ := rank_sum_ge hK A
  set U := Finset.univ.filter fun u : Fin n → K => r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ u = 1 ∧ (l ᵥ* M) ⬝ᵥ u = 0
    with hU
  have cU : 3 ^ (n - 3) ≤ U.card := by
    have := card_U_ge r0 l (l ᵥ* M) u0 h1 h2 h3
    rw [hK] at this; exact this
  set Z1 := Finset.univ.filter fun u : Fin n → K =>
    u ∈ LinearMap.ker M.mulVecLin ∧ l ⬝ᵥ u = 1 ∧ r0 ⬝ᵥ u = 1 with hZ1
  set Z2 := Finset.univ.filter fun u : Fin n → K =>
    ρ = 2 ∧ u ∈ LinearMap.range M.mulVecLin ∧ l ⬝ᵥ u = 1 with hZ2
  set Z3 := Finset.univ.filter fun u : Fin n → K =>
    σ = 2 ∧ u ∈ LinearMap.range N.mulVecLin ∧ l ⬝ᵥ u = 1 with hZ3
  have hkerM := finrank_ker_mulVec M
  have bZ1 : Z1.card ≤ 3 ^ (n - 4) := by
    by_cases h4 : 4 ≤ ρ
    · have hc := card_mem_submodule (LinearMap.ker M.mulVecLin)
      rw [hK] at hc
      have hsub : Z1 ⊆ Finset.univ.filter fun u : Fin n → K => u ∈ LinearMap.ker M.mulVecLin := by
        intro u hu
        simp only [hZ1, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.1
      have := Finset.card_le_card hsub
      have hp : 3 ^ finrank K (LinearMap.ker M.mulVecLin) ≤ 3 ^ (n - 4) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · by_cases h3' : ρ = 3
      · have hsec := card_section_le (LinearMap.ker M.mulVecLin) (dotLin l)
        rw [hK] at hsec
        have hsub : Z1 ⊆ Finset.univ.filter fun u : Fin n → K =>
            u ∈ LinearMap.ker M.mulVecLin ∧ dotLin l u = 1 := by
          intro u hu
          simp only [hZ1, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact ⟨hu.1, hu.2.1⟩
        have := Finset.card_le_card hsub
        have hp : 3 ^ (finrank K (LinearMap.ker M.mulVecLin) - 1) ≤ 3 ^ (n - 4) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have h2 : ρ = 2 := by omega
        have hl2' := hl2 h2
        have hnot : l - r0 ∉ annK M := by
          intro hm
          apply hl2'
          have : l = (l - r0) + r0 := by abel
          rw [this]
          exact Submodule.add_mem_sup hm (Submodule.mem_span_singleton_self r0)
        obtain ⟨z, hz, hzl⟩ := exists_ker_of_not_annK hnot
        set S' : Submodule K (Fin n → K) :=
          LinearMap.ker M.mulVecLin ⊓ LinearMap.ker (dotLin (l - r0)) with hS'
        have hlt : S' < LinearMap.ker M.mulVecLin := by
          refine lt_of_le_of_ne inf_le_left ?_
          intro h
          have hzK : z ∈ LinearMap.ker M.mulVecLin := by simpa using hz
          rw [← h] at hzK
          exact hzl hzK.2
        have hfr := Submodule.finrank_lt_finrank_of_lt hlt
        have hsec := card_section_le S' (dotLin r0)
        rw [hK] at hsec
        have hsub : Z1 ⊆ Finset.univ.filter fun u : Fin n → K => u ∈ S' ∧ dotLin r0 u = 1 := by
          intro u hu
          simp only [hZ1, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          refine ⟨⟨hu.1, ?_⟩, hu.2.2⟩
          show (l - r0) ⬝ᵥ u = 0
          rw [sub_dotProduct, hu.2.1, hu.2.2, sub_self]
        have := Finset.card_le_card hsub
        have hp : 3 ^ (finrank K S' - 1) ≤ 3 ^ (n - 4) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  have bZ2 : Z2.card ≤ (if ρ = 2 then 3 else 0) := by
    by_cases h : ρ = 2
    · rw [if_pos h]
      have hc := card_section_le (LinearMap.range M.mulVecLin) (dotLin l)
      have hf : finrank K (LinearMap.range M.mulVecLin) = 2 := by rw [← h]; rfl
      rw [hf, hK] at hc
      have : Z2 ⊆ Finset.univ.filter fun u : Fin n → K =>
          u ∈ LinearMap.range M.mulVecLin ∧ dotLin l u = 1 := by
        intro u hu
        simp only [hZ2, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2
      have := Finset.card_le_card this
      simpa using this.trans hc
    · rw [if_neg h]
      have : Z2 = ∅ := by
        ext u; simp [hZ2, h]
      rw [this]; simp
  have bZ3 : Z3.card ≤ (if σ = 2 then 3 else 0) := by
    by_cases h : σ = 2
    · rw [if_pos h]
      have hc := card_section_le (LinearMap.range N.mulVecLin) (dotLin l)
      have hf : finrank K (LinearMap.range N.mulVecLin) = 2 := by rw [← h]; rfl
      rw [hf, hK] at hc
      have : Z3 ⊆ Finset.univ.filter fun u : Fin n → K =>
          u ∈ LinearMap.range N.mulVecLin ∧ dotLin l u = 1 := by
        intro u hu
        simp only [hZ3, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2
      have := Finset.card_le_card this
      simpa using this.trans hc
    · rw [if_neg h]
      have : Z3 = ∅ := by
        ext u; simp [hZ3, h]
      rw [this]; simp
  have hnum := num_u5 n hn
  have hbad : (Z1 ∪ Z2 ∪ Z3).card < U.card := by
    have u1 := Finset.card_union_le Z1 Z2
    have u2 := Finset.card_union_le (Z1 ∪ Z2) Z3
    have hnb : ¬ (ρ = 2 ∧ σ = 2) := by omega
    by_cases hr2 : ρ = 2
    · have : ¬ σ = 2 := by omega
      rw [if_pos hr2] at bZ2; rw [if_neg this] at bZ3; omega
    · by_cases hs2 : σ = 2
      · rw [if_neg hr2] at bZ2; rw [if_pos hs2] at bZ3; omega
      · rw [if_neg hr2] at bZ2; rw [if_neg hs2] at bZ3; omega
  obtain ⟨u, huU, hubad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and] at huU
  simp only [Finset.mem_union, not_or] at hubad
  obtain ⟨⟨nZ1, nZ2⟩, nZ3⟩ := hubad
  have hAu : A *ᵥ u = u + M *ᵥ u := by rw [hM, sub_mulVec, one_mulVec]; abel
  refine ⟨u, huU.1, huU.2.1, huU.2.2, ?_, ?_, ?_⟩
  · intro h
    apply nZ1
    simp only [hZ1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simpa using h, huU.2.1, huU.1⟩
  · intro hρ2 y hy
    apply nZ2
    simp only [hZ2, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hρ2, ⟨y - u, ?_⟩, huU.2.1⟩
    show M *ᵥ (y - u) = u
    rw [Matrix.mulVec_sub, hy, hAu]; abel
  · intro hσ2 y hy
    apply nZ3
    simp only [hZ3, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hσ2, ⟨u - y, ?_⟩, huU.2.1⟩
    show N *ᵥ (u - y) = u
    have hAu' : A *ᵥ u = -u + N *ᵥ u := by rw [hN, add_mulVec, one_mulVec]; abel
    rw [Matrix.mulVec_sub, hy, hAu']; abel

end CFSG.LeanEval.Ore.F3
