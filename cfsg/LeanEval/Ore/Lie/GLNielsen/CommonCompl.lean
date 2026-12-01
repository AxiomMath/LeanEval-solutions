module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Extending a subspace while avoiding two subspaces of equal dimension (common complement)
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem exists_not_mem_both (A B : Submodule K V) (hA : A ≠ ⊤) (hB : B ≠ ⊤) :
    ∃ x, x ∉ A ∧ x ∉ B := by
  by_contra h
  push Not at h
  obtain ⟨u, hu⟩ : ∃ u, u ∉ A := by
    by_contra h'; push Not at h'; exact hA (eq_top_iff.2 fun x _ => h' x)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ B := by
    by_contra h'; push Not at h'; exact hB (eq_top_iff.2 fun x _ => h' x)
  have huB : u ∈ B := h u hu
  have hwA : w ∈ A := by by_contra hc; exact hw (h w hc)
  by_cases hs : u + w ∈ A
  · exact hu (by simpa using A.sub_mem hs hwA)
  · exact hw (by simpa using B.sub_mem (h _ hs) huB)

theorem finrank_sup_of_disjoint' (H U : Submodule K V) (h : Disjoint H U) :
    finrank K (H ⊔ U : Submodule K V) = finrank K H + finrank K U := by
  have := Submodule.finrank_sup_add_finrank_inf_eq H U
  rw [(disjoint_iff.1 h)] at this
  simpa using this

theorem disjoint_step (H₀ U : Submodule K V) (x : V) (h : Disjoint H₀ U)
    (hx : x ∉ H₀ ⊔ U) : Disjoint (H₀ ⊔ Submodule.span K {x}) U := by
  rw [Submodule.disjoint_def]
  intro y hy hyU
  obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, add_zero] at hyU ⊢
    exact Submodule.disjoint_def.1 h a ha hyU
  · exfalso
    apply hx
    have : x = c⁻¹ • (a + c • x - a) := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_right hyU)
      (Submodule.mem_sup_left ha))

/-- Given `H₀` disjoint from both `U₁, U₂` (of the same finrank `d`), `H₀` extends to `H` disjoint from
both with `finrank H + d = finrank V`.  (Add vectors one at a time outside `(U₁ ⊔ H) ∪ (U₂ ⊔ H)`;
a vector space is not a union of two proper subspaces.) -/
theorem exists_extend_avoiding (H₀ U₁ U₂ : Submodule K V) (h₁ : Disjoint H₀ U₁) (h₂ : Disjoint H₀ U₂)
    {d : ℕ} (hd₁ : finrank K U₁ = d) (hd₂ : finrank K U₂ = d) :
    ∃ H : Submodule K V, H₀ ≤ H ∧ Disjoint H U₁ ∧ Disjoint H U₂ ∧ finrank K H + d = finrank K V := by
  suffices key : ∀ k : ℕ, ∀ H₀ : Submodule K V, Disjoint H₀ U₁ → Disjoint H₀ U₂ →
      finrank K V = finrank K H₀ + d + k →
      ∃ H : Submodule K V, H₀ ≤ H ∧ Disjoint H U₁ ∧ Disjoint H U₂ ∧
        finrank K H + d = finrank K V by
    have h1 := finrank_sup_of_disjoint' H₀ U₁ h₁
    have h2 := Submodule.finrank_le (H₀ ⊔ U₁)
    exact key (finrank K V - finrank K H₀ - d) H₀ h₁ h₂ (by omega)
  intro k
  induction k with
  | zero =>
    intro H₀ h₁ h₂ hk
    exact ⟨H₀, le_rfl, h₁, h₂, by omega⟩
  | succ k ih =>
    intro H₀ h₁ h₂ hk
    have hA : H₀ ⊔ U₁ ≠ ⊤ := by
      intro h; have := finrank_sup_of_disjoint' H₀ U₁ h₁
      rw [h, finrank_top] at this; omega
    have hB : H₀ ⊔ U₂ ≠ ⊤ := by
      intro h; have := finrank_sup_of_disjoint' H₀ U₂ h₂
      rw [h, finrank_top] at this; omega
    obtain ⟨x, hxA, hxB⟩ := exists_not_mem_both _ _ hA hB
    have hxH : x ∉ H₀ := fun hx => hxA (Submodule.mem_sup_left hx)
    have hx0 : x ≠ 0 := by rintro rfl; exact hxH (Submodule.zero_mem _)
    have hdis : Disjoint H₀ (Submodule.span K {x}) :=
      (Submodule.disjoint_span_singleton' hx0).2 hxH
    have hf := finrank_sup_of_disjoint' _ _ hdis
    rw [finrank_span_singleton hx0] at hf
    obtain ⟨H, hH, hd1, hd2, hdim⟩ := ih (H₀ ⊔ Submodule.span K {x})
      (disjoint_step H₀ U₁ x h₁ hxA) (disjoint_step H₀ U₂ x h₂ hxB) (by omega)
    exact ⟨H, le_trans le_sup_left hH, hd1, hd2, hdim⟩

end CFSG.LeanEval.Ore.GLNielsen
