module

public import LeanEval.NikolovSegal.Inputs.PowerWidth.Basic
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SL
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Block unipotents are products of two `q`-th powers (node `pw-block`)

`R ⊆ ι` with `|R| = k`, `t₁ ∈ SL_k(K)` of order prime to `q` with `t₁ - 1` invertible. Let
`t ∈ SL_ι(K)`
act as `t₁` on the coordinates `R` (via any `R ≃ Fin k`) and as the identity elsewhere. The group
`V = {1 + X : X supported on R × Rᶜ}` is abelian (`X X' = 0`), normalised by `t`
(`t (1+X) t⁻¹ = 1 + t₁ X`), and `(1+Y) t (1+Y)⁻¹ t⁻¹ = 1 + (1 - t₁) Y`... i.e. `v ↦ v t v⁻¹ t⁻¹` is
`Y ↦ (1 - t₁)Y` up to sign, a bijection. Hence every element of `V` is `a t a⁻¹ t⁻¹`
(`isPowProd_two_conj_mul_inv`; or use `isPowProd_two_of_fpf`). Same for `X` supported on `Rᶜ × R`
(`Y ↦ Y(1 - t₁⁻¹)`).
-/

public section

namespace NikolovSegal.PowerWidth

open NikolovSegal.Quasisimple.Width Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] [Fintype K]

section blocks

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- `fromBlocks 1 X 0 1` as an element of `SL`. -/
private def upperSL (X : Matrix A B K) : SpecialLinearGroup (A ⊕ B) K :=
  ⟨fromBlocks 1 X 0 1, by rw [det_fromBlocks_zero₂₁]; simp⟩

private def lowerSL (X : Matrix B A K) : SpecialLinearGroup (A ⊕ B) K :=
  ⟨fromBlocks 1 0 X 1, by rw [det_fromBlocks_zero₁₂]; simp⟩

private theorem upperSL_isPowProd {q : ℕ} {t₁ : SpecialLinearGroup A K}
    (ht : Nat.Coprime (orderOf t₁) q) (ht1 : ((t₁ : Matrix A A K) - 1).det ≠ 0)
    (X : Matrix A B K) : IsPowProd q 2 (upperSL X) := by
  set M : Matrix A A K := (t₁ : Matrix A A K) - 1 with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 ht1
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hu
  set Y : Matrix A B K := -(M⁻¹ * X) with hY
  let t : SpecialLinearGroup (A ⊕ B) K := diag2 (t₁, 1)
  have ht' : Nat.Coprime (orderOf t) q :=
    Nat.Coprime.coprime_dvd_left (orderOf_map_dvd (diag2.comp (MonoidHom.inl _ _)) t₁) ht
  have key : upperSL X = upperSL Y * t * (upperSL Y)⁻¹ * t⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul]
    change fromBlocks 1 X 0 1 * fromBlocks (t₁ : Matrix A A K) 0 0 1 * fromBlocks 1 Y 0 1 =
      fromBlocks 1 Y 0 1 * fromBlocks (t₁ : Matrix A A K) 0 0 1
    simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add]
    have : (t₁ : Matrix A A K) * Y + X = Y := by
      have h2 : M * Y = -X := by
        rw [hY, Matrix.mul_neg, ← Matrix.mul_assoc, hMM, Matrix.one_mul]
      have h3 : (t₁ : Matrix A A K) * Y - Y = -X := by
        rw [← h2, hM, Matrix.sub_mul, Matrix.one_mul]
      rw [sub_eq_iff_eq_add] at h3
      rw [h3]; abel
    rw [this]
  rw [key]
  exact isPowProd_two_conj_mul_inv ht' _

private theorem lowerSL_isPowProd {q : ℕ} {t₁ : SpecialLinearGroup A K}
    (ht : Nat.Coprime (orderOf t₁) q) (ht1 : ((t₁ : Matrix A A K) - 1).det ≠ 0)
    (X : Matrix B A K) : IsPowProd q 2 (lowerSL X) := by
  set M : Matrix A A K := (t₁ : Matrix A A K) - 1 with hM
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 ht1
  have hMM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
  set Y : Matrix B A K := X * (t₁ : Matrix A A K) * M⁻¹ with hY
  let t : SpecialLinearGroup (A ⊕ B) K := diag2 (t₁, 1)
  have ht' : Nat.Coprime (orderOf t) q :=
    Nat.Coprime.coprime_dvd_left (orderOf_map_dvd (diag2.comp (MonoidHom.inl _ _)) t₁) ht
  have key : lowerSL X = lowerSL Y * t * (lowerSL Y)⁻¹ * t⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul]
    change fromBlocks 1 0 X 1 * fromBlocks (t₁ : Matrix A A K) 0 0 1 * fromBlocks 1 0 Y 1 =
      fromBlocks 1 0 Y 1 * fromBlocks (t₁ : Matrix A A K) 0 0 1
    simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add]
    have : X * (t₁ : Matrix A A K) + Y = Y * (t₁ : Matrix A A K) := by
      have h2 : Y * M = X * (t₁ : Matrix A A K) := by
        rw [hY, Matrix.mul_assoc, hMM, Matrix.mul_one]
      have h3 : Y * (t₁ : Matrix A A K) - Y = X * (t₁ : Matrix A A K) := by
        rw [← h2, hM, Matrix.mul_sub, Matrix.mul_one]
      rw [sub_eq_iff_eq_add] at h3
      exact h3.symm
    rw [this]
  rw [key]
  exact isPowProd_two_conj_mul_inv ht' _

end blocks

/-- The equivalence `ι ≃ Fin k ⊕ Rᶜ`. -/
private noncomputable def blockEquiv (R : Finset ι) {k : ℕ} (hR : R.card = k) : ι ≃ Fin k ⊕ {i // i
    ∉ R} :=
  (Equiv.sumCompl (· ∈ R)).symm.trans
    (Equiv.sumCongr ((Equiv.subtypeEquivRight (fun i => by simp)).trans
      ((R.equivFin).trans (finCongr hR))) (Equiv.refl _))

private theorem blockEquiv_inl {R : Finset ι} {k : ℕ} (hR : R.card = k) {i : ι} (h : i ∈ R) :
    ∃ a, blockEquiv R hR i = Sum.inl a := by
  rw [blockEquiv, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos h]
  exact ⟨_, rfl⟩

private theorem blockEquiv_inr {R : Finset ι} {k : ℕ} (hR : R.card = k) {i : ι} (h : i ∉ R) :
    ∃ b, blockEquiv R hR i = Sum.inr b := by
  rw [blockEquiv, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg h]
  exact ⟨_, rfl⟩

private theorem blockEquiv_mem {R : Finset ι} {k : ℕ} (hR : R.card = k) {i : ι} {a : Fin k}
    (h : blockEquiv R hR i = Sum.inl a) : i ∈ R := by
  by_contra hi
  obtain ⟨b, hb⟩ := blockEquiv_inr hR hi
  rw [hb] at h; cases h

private theorem blockEquiv_not_mem {R : Finset ι} {k : ℕ} (hR : R.card = k) {i : ι} {b}
    (h : blockEquiv R hR i = Sum.inr b) : i ∉ R := by
  intro hi
  obtain ⟨a, ha⟩ := blockEquiv_inl hR hi
  rw [ha] at h; cases h

theorem isPowProd_two_block_upper {q k : ℕ} (R : Finset ι) (hR : R.card = k)
    (t₁ : Matrix.SpecialLinearGroup (Fin k) K) (ht : Nat.Coprime (orderOf t₁) q)
    (ht1 : ((t₁ : Matrix (Fin k) (Fin k) K) - 1).det ≠ 0)
    (g : Matrix.SpecialLinearGroup ι K)
    (hg : ∀ i j, (g : Matrix ι ι K) i j ≠ (1 : Matrix ι ι K) i j → i ∈ R ∧ j ∉ R) :
    IsPowProd q 2 g := by
  set e := blockEquiv R hR with he
  set g' := slReindex e g with hg'
  let G : Matrix (Fin k ⊕ {i // i ∉ R}) (Fin k ⊕ {i // i ∉ R}) K := g'
  have key : ∀ x y, G x y ≠ (1 : Matrix _ _ K) x y →
      (∃ a, x = Sum.inl a) ∧ ∃ b, y = Sum.inr b := by
    intro x y hxy
    have hG : G x y = (g : Matrix ι ι K) (e.symm x) (e.symm y) := rfl
    have h1 : (1 : Matrix _ _ K) x y = (1 : Matrix ι ι K) (e.symm x) (e.symm y) := by
      simp [Matrix.one_apply]
    rw [hG, h1] at hxy
    obtain ⟨h1, h2⟩ := hg _ _ hxy
    obtain ⟨a, ha⟩ := blockEquiv_inl hR h1
    obtain ⟨b, hb⟩ := blockEquiv_inr hR h2
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · simpa [he] using congrArg e.symm ha
    · simpa [he] using congrArg e.symm hb
  have h11 : G.toBlocks₁₁ = 1 := by
    ext i j
    by_contra hne
    obtain ⟨-, b, hb⟩ := key (Sum.inl i) (Sum.inl j) (by simpa [toBlocks₁₁, Matrix.one_apply] using
        hne)
    exact absurd hb (by simp)
  have h21 : G.toBlocks₂₁ = 0 := by
    ext i j
    by_contra hne
    obtain ⟨⟨a, ha⟩, -⟩ := key (Sum.inr i) (Sum.inl j) (by simpa [toBlocks₂₁, Matrix.one_apply]
        using hne)
    exact absurd ha (by simp)
  have h22 : G.toBlocks₂₂ = 1 := by
    ext i j
    by_contra hne
    obtain ⟨⟨a, ha⟩, -⟩ := key (Sum.inr i) (Sum.inr j) (by simpa [toBlocks₂₂, Matrix.one_apply]
        using hne)
    exact absurd ha (by simp)
  have hc : g' = upperSL G.toBlocks₁₂ := by
    apply Subtype.ext
    change G = fromBlocks 1 G.toBlocks₁₂ 0 1
    rw [← h11, ← h21, ← h22, fromBlocks_toBlocks]
  have h2 := upperSL_isPowProd (q := q) ht ht1 G.toBlocks₁₂
  rw [← hc] at h2
  have := h2.of_mulEquiv (slReindex e).symm
  simpa [hg'] using this

theorem isPowProd_two_block_lower {q k : ℕ} (R : Finset ι) (hR : R.card = k)
    (t₁ : Matrix.SpecialLinearGroup (Fin k) K) (ht : Nat.Coprime (orderOf t₁) q)
    (ht1 : ((t₁ : Matrix (Fin k) (Fin k) K) - 1).det ≠ 0)
    (g : Matrix.SpecialLinearGroup ι K)
    (hg : ∀ i j, (g : Matrix ι ι K) i j ≠ (1 : Matrix ι ι K) i j → i ∉ R ∧ j ∈ R) :
    IsPowProd q 2 g := by
  set e := blockEquiv R hR with he
  set g' := slReindex e g with hg'
  let G : Matrix (Fin k ⊕ {i // i ∉ R}) (Fin k ⊕ {i // i ∉ R}) K := g'
  have key : ∀ x y, G x y ≠ (1 : Matrix _ _ K) x y →
      (∃ b, x = Sum.inr b) ∧ ∃ a, y = Sum.inl a := by
    intro x y hxy
    have hG : G x y = (g : Matrix ι ι K) (e.symm x) (e.symm y) := rfl
    have h1 : (1 : Matrix _ _ K) x y = (1 : Matrix ι ι K) (e.symm x) (e.symm y) := by
      simp [Matrix.one_apply]
    rw [hG, h1] at hxy
    obtain ⟨h1, h2⟩ := hg _ _ hxy
    obtain ⟨b, hb⟩ := blockEquiv_inr hR h1
    obtain ⟨a, ha⟩ := blockEquiv_inl hR h2
    refine ⟨⟨b, ?_⟩, ⟨a, ?_⟩⟩
    · simpa [he] using congrArg e.symm hb
    · simpa [he] using congrArg e.symm ha
  have h11 : G.toBlocks₁₁ = 1 := by
    ext i j
    by_contra hne
    obtain ⟨⟨b, hb⟩, -⟩ := key (Sum.inl i) (Sum.inl j) (by simpa [toBlocks₁₁, Matrix.one_apply]
        using hne)
    exact absurd hb (by simp)
  have h12 : G.toBlocks₁₂ = 0 := by
    ext i j
    by_contra hne
    obtain ⟨⟨b, hb⟩, -⟩ := key (Sum.inl i) (Sum.inr j) (by simpa [toBlocks₁₂, Matrix.one_apply]
        using hne)
    exact absurd hb (by simp)
  have h22 : G.toBlocks₂₂ = 1 := by
    ext i j
    by_contra hne
    obtain ⟨-, a, ha⟩ := key (Sum.inr i) (Sum.inr j) (by simpa [toBlocks₂₂, Matrix.one_apply] using
        hne)
    exact absurd ha (by simp)
  have hc : g' = lowerSL G.toBlocks₂₁ := by
    apply Subtype.ext
    change G = fromBlocks 1 0 G.toBlocks₂₁ 1
    rw [← h11, ← h12, ← h22, fromBlocks_toBlocks]
  have h2 := lowerSL_isPowProd (q := q) ht ht1 G.toBlocks₂₁
  rw [← hc] at h2
  have := h2.of_mulEquiv (slReindex e).symm
  simpa [hg'] using this

end NikolovSegal.PowerWidth
