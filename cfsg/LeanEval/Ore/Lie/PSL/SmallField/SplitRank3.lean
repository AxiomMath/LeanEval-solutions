module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitDlt
public import LeanEval.Ore.Lie.PSL.SmallField.SplitLin

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix Module

universe u

variable {K : Type u} [Field K] [Fintype K]

open scoped Classical in
theorem exists_l (hK : Fintype.card K = 2) {n : ℕ} (hn : 4 ≤ n) (M : Matrix (Fin n) (Fin n) K)
    (r0 c0 k0 : Fin n → K) (hc0 : c0 ≠ 0) (hk0 : k0 ≠ 0) (hρ : 3 ≤ M.rank) :
    ∃ l : Fin n → K, l ⬝ᵥ c0 = 1 ∧ l ⬝ᵥ k0 = 1 ∧ l ∉ S12 M r0 := by
  by_contra hno0
  have hno : ∀ l : Fin n → K, l ⬝ᵥ c0 = 1 → l ⬝ᵥ k0 = 1 → l ∈ S12 M r0 := by
    intro l h1 h2; by_contra h; exact hno0 ⟨l, h1, h2, h⟩
  have hsys : ∃ x : Fin n → K, ∀ i, x ⬝ᵥ ![c0, k0] i = ![1, 1] i := by
    apply exists_dot_eq
    intro s hs
    have hs' : s 0 • c0 + s 1 • k0 = 0 := by simpa [Fin.sum_univ_two] using hs
    rcases scalar01 hK (s 0) with h0 | h0 <;> rcases scalar01 hK (s 1) with h1 | h1
    · simp [Fin.sum_univ_two, h0, h1]
    · exfalso; apply hk0; simpa [h0, h1] using hs'
    · exfalso; apply hc0; simpa [h0, h1] using hs'
    · simp only [Fin.sum_univ_two, h0, h1]
      simp [add_self_eq_zero hK]
  obtain ⟨x0, hx0⟩ := hsys
  have hcard : 2 ^ (n - 2) ≤ _ := card_solset_ge hK ![c0, k0] ![1, 1] x0 hx0
  have hsub : (Finset.univ.filter fun x : Fin n → K => ∀ i, x ⬝ᵥ ![c0, k0] i = ![1, 1] i) ⊆
      Finset.univ.filter fun x : Fin n → K => x ∈ S12 M r0 ∧ c0 ⬝ᵥ x = 1 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have h1 : x ⬝ᵥ c0 = 1 := by simpa using hx 0
    have h2 : x ⬝ᵥ k0 = 1 := by simpa using hx 1
    exact ⟨hno x h1 h2, by rw [dotProduct_comm]; exact h1⟩
  have h1 := Finset.card_le_card hsub
  have h2 := half_card hK (S12 M r0) c0
  have h3 : (Finset.univ.filter fun x : Fin n → K => x ∈ S12 M r0).card = 2 ^ finrank K (S12 M r0) := by
    rw [← natCard_eq_two_pow hK, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h4 := finrank_S12 M r0
  have h5 : finrank K (S12 M r0) ≤ n - 2 := by omega
  have h6 : 2 ^ finrank K (S12 M r0) ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by norm_num) h5
  have h9 : 0 < 2 ^ (n - 2) := by positivity
  omega


open scoped Classical in
theorem exists_u (hK : Fintype.card K = 2) {n : ℕ} (hn : 4 ≤ n) (M : Matrix (Fin n) (Fin n) K)
    (r0 l : Fin n → K) (hr0 : r0 ≠ 0) (hl0 : l ≠ 0) (hlM : l ᵥ* M ≠ 0) (hrM : l ᵥ* M ≠ r0)
    (hlA : l ᵥ* M ≠ l) (hρ : 3 ≤ M.rank) :
    ∃ u : Fin n → K, r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ u = 1 ∧ (l ᵥ* M) ⬝ᵥ u = 0 ∧ M *ᵥ u ≠ 0 := by
  by_contra hno0
  have hno : ∀ u : Fin n → K, u ⬝ᵥ r0 = 1 → u ⬝ᵥ l = 1 → u ⬝ᵥ (l ᵥ* M) = 0 → M *ᵥ u = 0 := by
    intro u h1 h2 h3
    by_contra h
    rw [dotProduct_comm] at h1 h2 h3
    exact hno0 ⟨u, h1, h2, h3, h⟩
  have hsys : ∃ x : Fin n → K, ∀ i, x ⬝ᵥ ![r0, l, l ᵥ* M] i = ![1, 1, 0] i := by
    apply exists_dot_eq
    intro s hs
    have hs' : s 0 • r0 + s 1 • l + s 2 • (l ᵥ* M) = 0 := by simpa [Fin.sum_univ_three] using hs
    rcases scalar01 hK (s 0) with h0 | h0 <;> rcases scalar01 hK (s 1) with h1 | h1 <;>
      rcases scalar01 hK (s 2) with h2 | h2
    · simp [Fin.sum_univ_three, h0, h1, h2]
    · exfalso; apply hlM; simpa [h0, h1, h2] using hs'
    · exfalso; apply hl0; simpa [h0, h1, h2] using hs'
    · exfalso; apply hlA; simp only [h0, h1, h2, zero_smul, one_smul, zero_add] at hs'
      exact (vec_eq_of_add_eq_zero hK hs').symm
    · exfalso; apply hr0; simpa [h0, h1, h2] using hs'
    · exfalso; apply hrM; simp only [h0, h1, h2, zero_smul, one_smul, zero_add, add_zero] at hs'
      exact (vec_eq_of_add_eq_zero hK hs').symm
    · simp [Fin.sum_univ_three, h0, h1, h2, add_self_eq_zero hK]
    · simp [Fin.sum_univ_three, h0, h1, h2, add_self_eq_zero hK]
  obtain ⟨x0, hx0⟩ := hsys
  have hcard : 2 ^ (n - 3) ≤ _ := card_solset_ge hK ![r0, l, l ᵥ* M] ![1, 1, 0] x0 hx0
  have hsub : (Finset.univ.filter fun x : Fin n → K => ∀ i, x ⬝ᵥ ![r0, l, l ᵥ* M] i = ![1, 1, 0] i) ⊆
      (Finset.univ.filter fun x : Fin n → K => x ∈ LinearMap.ker M.mulVecLin) \ {0} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have h1 : x ⬝ᵥ r0 = 1 := by simpa using hx 0
    have h2 : x ⬝ᵥ l = 1 := by simpa using hx 1
    have h3 : x ⬝ᵥ (l ᵥ* M) = 0 := by simpa using hx 2
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨hno x h1 h2 h3, ?_⟩
    rintro rfl
    simp at h2
  have h1 := Finset.card_le_card hsub
  have h2 : (Finset.univ.filter fun x : Fin n → K => x ∈ LinearMap.ker M.mulVecLin).card =
      2 ^ finrank K (LinearMap.ker M.mulVecLin) := by
    rw [← natCard_eq_two_pow hK, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h3 := finrank_ker_mulVec M
  have h4 : 2 ^ finrank K (LinearMap.ker M.mulVecLin) ≤ 2 ^ (n - 3) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : ((Finset.univ.filter fun x : Fin n → K => x ∈ LinearMap.ker M.mulVecLin) \ {0}).card <
      (Finset.univ.filter fun x : Fin n → K => x ∈ LinearMap.ker M.mulVecLin).card := by
    apply Finset.card_lt_card
    apply Finset.sdiff_ssubset
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      simp
    · exact ⟨0, by simp⟩
  omega


theorem split_vec_rank3 (hK : Fintype.card K = 2) (k : ℕ) (hk : 2 ≤ k)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hdet : IsUnit A.det)
    (c0 r0 : Fin (k + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) (hρ : 3 ≤ (A - 1).rank) :
    ∃ u l : Fin (k + 2) → K, l ⬝ᵥ u = 1 ∧ r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ c0 = 1 ∧
      (A - 1) *ᵥ u ≠ 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ u) = 0 ∧
      (∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0) ∧
      ((∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧ dlt A u l x1 ≠ 0 ∧ dlt A u l x2 ≠ 0 ∧
        dlt A u l x1 ≠ dlt A u l x2) ∨ (k = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dlt A u l x = 0)) := by
  have hn : 4 ≤ k + 2 := by omega
  set M := A - 1 with hMdef
  have hkerdim := finrank_ker_mulVec M
  -- an auxiliary kernel vector
  have hk0 : ∃ k0 : Fin (k + 2) → K, k0 ≠ 0 ∧ (M.rank = 3 → M *ᵥ k0 = 0) := by
    by_cases h3 : M.rank = 3
    · have hpos : 0 < finrank K (LinearMap.ker M.mulVecLin) := by omega
      have hne : LinearMap.ker M.mulVecLin ≠ ⊥ := by
        intro h; rw [h] at hpos; simp at hpos
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨x, hx0, fun _ => by simpa using hx⟩
    · exact ⟨c0, hc, fun h => absurd h h3⟩
  obtain ⟨k0, hk00, hk0K⟩ := hk0
  obtain ⟨l, hlc, hlk, hlS⟩ := exists_l hK hn M r0 c0 k0 hc hk00 hρ
  have hlM : l ᵥ* M ≠ 0 := by
    intro h
    apply hlS
    show Matrix.vecMulLinear M l ∈ Submodule.span K {r0}
    simp [h]
  have hrM : l ᵥ* M ≠ r0 := by
    intro h
    apply hlS
    show Matrix.vecMulLinear M l ∈ Submodule.span K {r0}
    simp [h, Submodule.mem_span_singleton_self]
  have hl0 : l ≠ 0 := by
    intro h; rw [h] at hlc; simp at hlc
  have hlA : l ᵥ* M ≠ l := by
    intro h
    have h1 : l ᵥ* A = 0 := by
      have : A = M + 1 := by rw [hMdef]; abel
      rw [this, Matrix.vecMul_add, Matrix.vecMul_one, h]
      exact by ext i; simp [add_self_eq_zero hK]
    have hinj := (Matrix.vecMul_injective_iff_isUnit (A := A)).2
      ((Matrix.isUnit_iff_isUnit_det A).2 hdet)
    apply hl0
    apply hinj
    simpa using h1
  obtain ⟨u, hru, hlu, hlMu, hMu⟩ := exists_u hK hn M r0 l hr hl0 hlM hrM hlA hρ
  have hlMu' : l ⬝ᵥ (M *ᵥ u) = 0 := by rw [Matrix.dotProduct_mulVec]; exact hlMu
  refine ⟨u, l, hlu, hru, hlc, hMu, hlMu', ?_, Or.inl ?_⟩
  · -- l ∘ M ≠ 0 on ker l
    have : ∃ y, (l ᵥ* M) ⬝ᵥ y ≠ 0 := by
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
  · apply exists_two_dlt hK A u l hlu hn
    show finrank K (LinearMap.ker M.mulVecLin ⊓ LinearMap.ker (dotLin l) :
          Submodule K (Fin (k + 2) → K)) + 4 ≤ k + 2
    by_cases h4 : 4 ≤ M.rank
    · have : finrank K (LinearMap.ker M.mulVecLin ⊓ LinearMap.ker (dotLin l) :
          Submodule K (Fin (k + 2) → K)) ≤ finrank K (LinearMap.ker M.mulVecLin) :=
        Submodule.finrank_mono inf_le_left
      omega
    · have h3 : M.rank = 3 := by omega
      have hk0M := hk0K h3
      have hlt : (LinearMap.ker M.mulVecLin ⊓ LinearMap.ker (dotLin l) :
          Submodule K (Fin (k + 2) → K)) < LinearMap.ker M.mulVecLin := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro h
        have : k0 ∈ LinearMap.ker M.mulVecLin := by simpa using hk0M
        rw [← h] at this
        have h2 : l ⬝ᵥ k0 = 0 := this.2
        rw [hlk] at h2
        exact one_ne_zero h2
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega

end CFSG.LeanEval.Ore.F2
