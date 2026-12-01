module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitDlt
public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitVec3

/-!
Kernel-dimension bound for the maps `x ↦ X x - l(X x) • w` on `H = ker l`: for `X = A ∓ 1`, `w = A u`
it gives two independent images (`rank (D' ∓ 1) ≥ 2`).
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K]

theorem exists_indep_pair {n : ℕ} (W : Submodule K (Fin n → K)) (h : 2 ≤ finrank K W) :
    ∃ a ∈ W, ∃ b ∈ W, ∀ s t : K, s • a + t • b = 0 → s = 0 ∧ t = 0 := by
  have h1 : ∃ a ∈ W, a ≠ 0 := by
    by_contra hno
    push Not at hno
    have : W = ⊥ := by
      rw [eq_bot_iff]; intro x hx; simpa using hno x hx
    rw [this] at h; simp at h
  obtain ⟨a, ha, ha0⟩ := h1
  have h2 : ∃ b ∈ W, b ∉ Submodule.span K {a} := by
    by_contra hno
    push Not at hno
    have hle : W ≤ Submodule.span K {a} := hno
    have := Submodule.finrank_mono hle
    have h3 : finrank K (Submodule.span K {a}) ≤ 1 := by
      simpa using finrank_span_le_card (R := K) ({a} : Set (Fin n → K))
    omega
  obtain ⟨b, hb, hba⟩ := h2
  refine ⟨a, ha, b, hb, fun s t hst => ?_⟩
  have ht : t = 0 := by
    by_contra ht
    apply hba
    rw [Submodule.mem_span_singleton]
    refine ⟨-(s / t), ?_⟩
    have : t • b = -(s • a) := eq_neg_of_add_eq_zero_right hst
    have hb' : b = (-(s / t)) • a := by
      have h4 : b = t⁻¹ • (t • b) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [h4, this, smul_neg, smul_smul, ← neg_smul]
      congr 1
      field_simp
    exact hb'.symm
  subst ht
  refine ⟨?_, rfl⟩
  simp only [zero_smul, add_zero] at hst
  rcases smul_eq_zero.1 hst with h | h
  · exact h
  · exact absurd h ha0

/-- the map `x ↦ X x - l (X x) • w` -/
@[expose] def dltX {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (w l x : Fin n → K) : Fin n → K :=
  X *ᵥ x - (l ⬝ᵥ (X *ᵥ x)) • w

@[expose] def dltXLin {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (w l : Fin n → K) :
    (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun x := dltX X w l x
  map_add' x y := by
    simp only [dltX, Matrix.mulVec_add, dotProduct_add, add_smul]
    abel
  map_smul' c x := by
    simp only [dltX, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
      smul_sub, smul_smul]

theorem finrank_inf_ker_dltX [Fintype K] {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (w l : Fin n → K)
    (hcase : 4 ≤ X.rank ∨ (X.rank = 3 ∧ ∃ k, X *ᵥ k = 0 ∧ l ⬝ᵥ k ≠ 0) ∨
      (X.rank = 2 ∧ (∃ k, X *ᵥ k = 0 ∧ l ⬝ᵥ k ≠ 0) ∧ ∀ y, X *ᵥ y ≠ w)) :
    finrank K (LinearMap.ker (dotLin l) ⊓ LinearMap.ker (dltXLin X w l) :
      Submodule K (Fin n → K)) + 3 ≤ n := by
  set S : Submodule K (Fin n → K) := Submodule.comap X.mulVecLin (Submodule.span K {w}) with hS
  set H : Submodule K (Fin n → K) := LinearMap.ker (dotLin l) with hH
  have hkerS : LinearMap.ker X.mulVecLin ≤ S := by
    intro x hx
    rw [hS, Submodule.mem_comap]
    have : X.mulVecLin x = 0 := hx
    rw [this]; exact Submodule.zero_mem _
  have hdltS : LinearMap.ker (dltXLin X w l) ≤ S := by
    intro x hx
    rw [hS, Submodule.mem_comap, Submodule.mem_span_singleton]
    have hx' : dltX X w l x = 0 := hx
    refine ⟨l ⬝ᵥ (X *ᵥ x), ?_⟩
    have := sub_eq_zero.1 hx'
    simpa using this.symm
  have hK := finrank_ker_mulVec X
  have hSker : (S ⊓ LinearMap.ker X.mulVecLin : Submodule K (Fin n → K)) = LinearMap.ker X.mulVecLin :=
    inf_eq_right.2 hkerS
  have hmap : S.map X.mulVecLin ≤ Submodule.span K {w} := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hspan : finrank K (Submodule.span K {w}) ≤ 1 := by
    simpa using finrank_span_le_card (R := K) ({w} : Set (Fin n → K))
  have hS1 := finrank_le_map_add_inf_ker X.mulVecLin S
  rw [hSker] at hS1
  have hS2 : finrank K S ≤ finrank K (LinearMap.ker X.mulVecLin) + 1 := by
    have := Submodule.finrank_mono hmap
    omega
  have hWS : (H ⊓ LinearMap.ker (dltXLin X w l) : Submodule K (Fin n → K)) ≤ S ⊓ H := by
    intro x hx
    exact ⟨hdltS hx.2, hx.1⟩
  have hW1 := Submodule.finrank_mono hWS
  have hlt : ∀ k, X *ᵥ k = 0 → l ⬝ᵥ k ≠ 0 →
      finrank K (S ⊓ H : Submodule K (Fin n → K)) + 1 ≤ finrank K S := by
    intro k hk hlk
    have hkS : k ∈ S := hkerS (by simpa using hk)
    have hlt : (S ⊓ H : Submodule K (Fin n → K)) < S := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro h
      have : k ∈ S ⊓ H := by rw [h]; exact hkS
      exact hlk this.2
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hSS : finrank K (S ⊓ H : Submodule K (Fin n → K)) ≤ finrank K S :=
    Submodule.finrank_mono inf_le_left
  rcases hcase with h4 | ⟨h3, k, hk, hlk⟩ | ⟨h2, ⟨k, hk, hlk⟩, hw⟩
  · omega
  · have := hlt k hk hlk
    omega
  · have hmap0 : S.map X.mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩
      have hx' : X.mulVecLin x ∈ Submodule.span K {w} := hx
      rw [Submodule.mem_span_singleton] at hx'
      obtain ⟨t, ht⟩ := hx'
      by_cases ht0 : t = 0
      · subst ht0; simp at ht; simpa using ht.symm
      · exfalso
        apply hw (t⁻¹ • x)
        rw [Matrix.mulVec_smul]
        have : X *ᵥ x = t • w := ht.symm
        rw [this, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    have h5 : finrank K (S.map X.mulVecLin) = 0 := by rw [hmap0]; simp
    have := hlt k hk hlk
    omega

theorem exists_two_dltX [Fintype K] {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (w l u : Fin n → K)
    (hlu : l ⬝ᵥ u = 1)
    (hcase : 4 ≤ X.rank ∨ (X.rank = 3 ∧ ∃ k, X *ᵥ k = 0 ∧ l ⬝ᵥ k ≠ 0) ∨
      (X.rank = 2 ∧ (∃ k, X *ᵥ k = 0 ∧ l ⬝ᵥ k ≠ 0) ∧ ∀ y, X *ᵥ y ≠ w)) :
    ∃ x1 x2 : Fin n → K, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧
      ∀ s t : K, s • dltX X w l x1 + t • dltX X w l x2 = 0 → s = 0 ∧ t = 0 := by
  set H := LinearMap.ker (dotLin l) with hH
  have hHdim : finrank K H + 1 = n := finrank_dot_ker l u hlu
  have h1 := finrank_inf_ker_dltX X w l hcase
  have h2 := finrank_le_map_add_inf_ker (dltXLin X w l) H
  have h3 : (H ⊓ LinearMap.ker (dltXLin X w l) : Submodule K (Fin n → K)) =
      (H ⊓ LinearMap.ker (dltXLin X w l) : Submodule K (Fin n → K)) := rfl
  have h4 : finrank K (H ⊓ LinearMap.ker (dltXLin X w l) : Submodule K (Fin n → K)) =
      finrank K (LinearMap.ker (dotLin l) ⊓ LinearMap.ker (dltXLin X w l) :
        Submodule K (Fin n → K)) := rfl
  have hW : 2 ≤ finrank K (H.map (dltXLin X w l)) := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := exists_indep_pair _ hW
  obtain ⟨x1, hx1, rfl⟩ := ha
  obtain ⟨x2, hx2, rfl⟩ := hb
  exact ⟨x1, x2, hx1, hx2, hab⟩

theorem hM_of_case [Fintype K] {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (u l : Fin (k + 2) → K)
    (hlu : l ⬝ᵥ u = 1)
    (hcase : 4 ≤ (A - 1).rank ∨ ((A - 1).rank = 3 ∧ ∃ z, (A - 1) *ᵥ z = 0 ∧ l ⬝ᵥ z ≠ 0) ∨
      ((A - 1).rank = 2 ∧ (∃ z, (A - 1) *ᵥ z = 0 ∧ l ⬝ᵥ z ≠ 0) ∧ ∀ y, (A - 1) *ᵥ y ≠ A *ᵥ u)) :
    ∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧
      ∀ s t : K, s • dlt A u l x1 + t • dlt A u l x2 = 0 → s = 0 ∧ t = 0 := by
  obtain ⟨x1, x2, h1, h2, h3⟩ := exists_two_dltX (A - 1) (A *ᵥ u) l u hlu hcase
  have e : ∀ x, dlt A u l x = dltX (A - 1) (A *ᵥ u) l x := by
    intro x
    have : A *ᵥ u = u + (A - 1) *ᵥ u := by rw [sub_mulVec, one_mulVec]; abel
    simp only [dlt, dltX, this]
  exact ⟨x1, x2, h1, h2, fun s t h => h3 s t (by simpa only [e] using h)⟩

theorem hP_of_case [Fintype K] {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (u l : Fin (k + 2) → K)
    (hlu : l ⬝ᵥ u = 1)
    (hcase : 4 ≤ (A + 1).rank ∨ ((A + 1).rank = 3 ∧ ∃ z, (A + 1) *ᵥ z = 0 ∧ l ⬝ᵥ z ≠ 0) ∨
      ((A + 1).rank = 2 ∧ (∃ z, (A + 1) *ᵥ z = 0 ∧ l ⬝ᵥ z ≠ 0) ∧ ∀ y, (A + 1) *ᵥ y ≠ A *ᵥ u)) :
    ∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧
      ∀ s t : K, s • dltP A u l x1 + t • dltP A u l x2 = 0 → s = 0 ∧ t = 0 := by
  obtain ⟨x1, x2, h1, h2, h3⟩ := exists_two_dltX (A + 1) (A *ᵥ u) l u hlu hcase
  have e : ∀ x, l ⬝ᵥ x = 0 → dltP A u l x = dltX (A + 1) (A *ᵥ u) l x := by
    intro x hx
    have hAu : A *ᵥ u = u + (A - 1) *ᵥ u := by rw [sub_mulVec, one_mulVec]; abel
    have hl : l ⬝ᵥ ((A + 1) *ᵥ x) = l ⬝ᵥ ((A - 1) *ᵥ x) := by
      have : (A + 1) *ᵥ x = (A - 1) *ᵥ x + (2 : K) • x := by
        rw [add_mulVec, sub_mulVec, one_mulVec]
        ext i; simp; ring
      rw [this, dotProduct_add, dotProduct_smul, hx]; simp
    simp only [dltP, dlt, dltX, hl, hAu]
    have : (A + 1) *ᵥ x = (A - 1) *ᵥ x + (2 : K) • x := by
      rw [add_mulVec, sub_mulVec, one_mulVec]
      ext i; simp; ring
    rw [this]
    abel
  exact ⟨x1, x2, h1, h2, fun s t h => h3 s t (by simpa only [e x1 h1, e x2 h2] using h)⟩

end CFSG.LeanEval.Ore.F3
