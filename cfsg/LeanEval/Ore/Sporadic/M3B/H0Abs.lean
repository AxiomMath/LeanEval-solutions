module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Tactic.Group

/-!
# M-3B P8: abstract index-2 lemma

If `b₁` inverts `w ≠ 1`, `b₂` and `S` centralise `w`, and `b₁` normalises `⟨S⟩`, then the
centraliser of `w` in `⟨b₁, b₂, S⟩` is `⟨b₂, b₁², b₁ b₂ b₁⁻¹, S⟩`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

variable {G : Type*} [Group G]

/-- the explicit generators of the index-2 subgroup -/
@[expose] def absGens (b₁ b₂ : G) (S : Set G) : Set G := {b₂, b₁ ^ 2, b₁ * b₂ * b₁⁻¹} ∪ S

section Abs

variable {w b₁ b₂ : G} {S : Set G}

theorem absGens_conj (hS : ∀ g ∈ Subgroup.closure S, b₁ * g * b₁⁻¹ ∈ Subgroup.closure S)
    {k : G} (hk : k ∈ Subgroup.closure (absGens b₁ b₂ S)) :
    b₁ * k * b₁⁻¹ ∈ Subgroup.closure (absGens b₁ b₂ S) := by
  have hb2 : b₂ ∈ Subgroup.closure (absGens b₁ b₂ S) :=
    Subgroup.subset_closure (Or.inl (Or.inl rfl))
  have hb1 : b₁ ^ 2 ∈ Subgroup.closure (absGens b₁ b₂ S) :=
    Subgroup.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
  have hb3 : b₁ * b₂ * b₁⁻¹ ∈ Subgroup.closure (absGens b₁ b₂ S) :=
    Subgroup.subset_closure (Or.inl (Or.inr (Or.inr rfl)))
  induction hk using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with (rfl | rfl | rfl) | hx
    · exact hb3
    · have : b₁ * b₁ ^ 2 * b₁⁻¹ = b₁ ^ 2 := by simp only [pow_two]; group
      rw [this]; exact hb1
    · have : b₁ * (b₁ * b₂ * b₁⁻¹) * b₁⁻¹ = b₁ ^ 2 * b₂ * (b₁ ^ 2)⁻¹ := by simp only [pow_two]; group
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hb1 hb2) (Subgroup.inv_mem _ hb1)
    · have := hS x (Subgroup.subset_closure hx)
      exact Subgroup.closure_mono Set.subset_union_right this
  | one => simp [Subgroup.one_mem]
  | mul x y _ _ ihx ihy =>
    have : b₁ * (x * y) * b₁⁻¹ = (b₁ * x * b₁⁻¹) * (b₁ * y * b₁⁻¹) := by group
    rw [this]; exact Subgroup.mul_mem _ ihx ihy
  | inv x _ ihx =>
    have : b₁ * x⁻¹ * b₁⁻¹ = (b₁ * x * b₁⁻¹)⁻¹ := by group
    rw [this]; exact Subgroup.inv_mem _ ihx

theorem absGens_cases (h1 : b₁⁻¹ * w * b₁ = w⁻¹) (h2 : b₂⁻¹ * w * b₂ = w)
    (hSw : ∀ x ∈ S, x⁻¹ * w * x = w)
    (hS : ∀ g ∈ Subgroup.closure S, b₁ * g * b₁⁻¹ ∈ Subgroup.closure S)
    {g : G} (hg : g ∈ Subgroup.closure ({b₁, b₂} ∪ S)) :
    (g ∈ Subgroup.closure (absGens b₁ b₂ S) ∧ g⁻¹ * w * g = w) ∨
    (g * b₁⁻¹ ∈ Subgroup.closure (absGens b₁ b₂ S) ∧ g⁻¹ * w * g = w⁻¹) := by
  have hb1 : b₁ ^ 2 ∈ Subgroup.closure (absGens b₁ b₂ S) :=
    Subgroup.subset_closure (Or.inl (Or.inr (Or.inl rfl)))
  have hc : ∀ k ∈ Subgroup.closure (absGens b₁ b₂ S), b₁ * k * b₁⁻¹ ∈ Subgroup.closure (absGens b₁ b₂ S) :=
    fun k hk => absGens_conj hS hk
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with (rfl | rfl) | hx
    · right; refine ⟨by simp [Subgroup.one_mem], h1⟩
    · left; exact ⟨Subgroup.subset_closure (Or.inl (Or.inl rfl)), h2⟩
    · left; exact ⟨Subgroup.subset_closure (Or.inr hx), hSw x hx⟩
  | one => left; simp [Subgroup.one_mem]
  | mul x y _ _ ihx ihy =>
    have e : (x * y)⁻¹ * w * (x * y) = y⁻¹ * (x⁻¹ * w * x) * y := by group
    rcases ihx with ⟨kx, cx⟩ | ⟨kx, cx⟩ <;> rcases ihy with ⟨ky, cy⟩ | ⟨ky, cy⟩
    · left; exact ⟨Subgroup.mul_mem _ kx ky, by rw [e, cx, cy]⟩
    · right
      refine ⟨?_, by rw [e, cx, cy]⟩
      have : x * y * b₁⁻¹ = x * (y * b₁⁻¹) := by group
      rw [this]; exact Subgroup.mul_mem _ kx ky
    · right
      refine ⟨?_, ?_⟩
      · have : x * y * b₁⁻¹ = (x * b₁⁻¹) * (b₁ * y * b₁⁻¹) := by group
        rw [this]; exact Subgroup.mul_mem _ kx (hc y ky)
      · rw [e, cx]
        have : y⁻¹ * w⁻¹ * y = (y⁻¹ * w * y)⁻¹ := by group
        rw [this, cy]
    · left
      refine ⟨?_, ?_⟩
      · have : x * y = (x * b₁⁻¹) * (b₁ * (y * b₁⁻¹) * b₁⁻¹) * b₁ ^ 2 := by simp only [pow_two]; group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ kx (hc _ ky)) hb1
      · rw [e, cx]
        have : y⁻¹ * w⁻¹ * y = (y⁻¹ * w * y)⁻¹ := by group
        rw [this, cy, inv_inv]
  | inv x _ ihx =>
    have e : (x⁻¹)⁻¹ * w * x⁻¹ = x * w * x⁻¹ := by group
    rcases ihx with ⟨kx, cx⟩ | ⟨kx, cx⟩
    · left
      refine ⟨Subgroup.inv_mem _ kx, ?_⟩
      rw [e]
      calc x * w * x⁻¹ = x * (x⁻¹ * w * x) * x⁻¹ := by rw [cx]
        _ = w := by group
    · right
      have k2 : x⁻¹ * b₁⁻¹ ∈ Subgroup.closure (absGens b₁ b₂ S) := by
        have : x⁻¹ * b₁⁻¹ = (b₁ ^ 2)⁻¹ * (b₁ * (x * b₁⁻¹)⁻¹ * b₁⁻¹) := by simp only [pow_two]; group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hb1) (hc _ (Subgroup.inv_mem _ kx))
      refine ⟨k2, ?_⟩
      rw [e]
      have h3 : (x * w * x⁻¹)⁻¹ = w := by
        calc (x * w * x⁻¹)⁻¹ = x * w⁻¹ * x⁻¹ := by group
          _ = x * (x⁻¹ * w * x) * x⁻¹ := by rw [cx]
          _ = w := by group
      exact inv_eq_iff_eq_inv.1 h3

theorem absGens_cent (h1 : b₁⁻¹ * w * b₁ = w⁻¹) (h2 : b₂⁻¹ * w * b₂ = w)
    (hSw : ∀ x ∈ S, x⁻¹ * w * x = w) : ∀ x ∈ absGens b₁ b₂ S, x⁻¹ * w * x = w := by
  have h1' : b₁ * w * b₁⁻¹ = w⁻¹ := by
    have h3 : (b₁ * w * b₁⁻¹)⁻¹ = w := by
      calc (b₁ * w * b₁⁻¹)⁻¹ = b₁ * w⁻¹ * b₁⁻¹ := by group
        _ = b₁ * (b₁⁻¹ * w * b₁) * b₁⁻¹ := by rw [h1]
        _ = w := by group
    exact inv_eq_iff_eq_inv.1 h3
  intro x hx
  rcases hx with (hx | hx | hx) | hx
  · rw [hx]; exact h2
  · rw [hx]
    calc (b₁ ^ 2)⁻¹ * w * b₁ ^ 2 = b₁⁻¹ * (b₁⁻¹ * w * b₁) * b₁ := by simp only [pow_two]; group
      _ = b₁⁻¹ * w⁻¹ * b₁ := by rw [h1]
      _ = (b₁⁻¹ * w * b₁)⁻¹ := by group
      _ = w := by rw [h1, inv_inv]
  · rw [hx]
    calc (b₁ * b₂ * b₁⁻¹)⁻¹ * w * (b₁ * b₂ * b₁⁻¹)
        = b₁ * (b₂⁻¹ * (b₁⁻¹ * w * b₁) * b₂) * b₁⁻¹ := by group
      _ = b₁ * (b₂⁻¹ * w * b₂)⁻¹ * b₁⁻¹ := by rw [h1]; group
      _ = (b₁ * w * b₁⁻¹)⁻¹ := by rw [h2]; group
      _ = w := by rw [h1', inv_inv]
  · exact hSw x hx

end Abs

end CFSG.LeanEval.Ore.M3B
