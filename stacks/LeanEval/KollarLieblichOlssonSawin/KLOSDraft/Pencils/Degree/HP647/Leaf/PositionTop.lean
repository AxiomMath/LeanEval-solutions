module

public import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure
public import StacksFrontier.Topology.Dimension.UnionDimension
public import StacksFrontier.Topology.Dimension.Krull
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SpecialFibreDimension

set_option maxSynthPendingDepth 3

/-!
# Dimension of a closed set versus heights of its points

For a closed subset `F` of a scheme, `dim F + 2 ≤ dim closure z` iff every point `b ∈ F` has
`height b + 2 ≤ height z`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.HP647.Leaf

variable {X : Scheme.{u}}

theorem height_add_two_le_of_dim_add_two_le {F : Set X} (z : X)
    (h : topologicalKrullDim F + 2 ≤ (height z : WithBot ℕ∞)) (hF : IsClosed F) :
    ∀ b ∈ F, height b + 2 ≤ height z := by
  intro b hb
  have hsub : closure ({b} : Set X) ⊆ F := hF.closure_subset_iff.2 (Set.singleton_subset_iff.2 hb)
  have h1 := topologicalKrullDim_le_of_subset hsub
  rw [topologicalKrullDim_closure_singleton_eq_height] at h1
  have h2 : (height b : WithBot ℕ∞) + 2 ≤ (height z : WithBot ℕ∞) :=
    (add_le_add_left h1 _).trans h
  exact WithBot.coe_le_coe.1 (by simpa using h2)

theorem dim_add_two_le_of_height_add_two_le {F : Set X} (z : X) (hF : IsClosed F)
    (h : ∀ b ∈ F, height b + 2 ≤ height z) :
    topologicalKrullDim F + 2 ≤ (height z : WithBot ℕ∞) := by
  by_cases hz : height z = ⊤
  · rw [hz]
    generalize topologicalKrullDim F = d
    induction d using WithBot.recBotCoe with
    | bot => simp
    | coe a =>
      induction a using ENat.recTopCoe with
      | top => simp
      | coe a => exact WithBot.coe_le_coe.2 (by simp)
  rcases Set.eq_empty_or_nonempty F with rfl | ⟨x₀, hx₀⟩
  · have : topologicalKrullDim (∅ : Set X) = ⊥ := (topologicalKrullDim_eq_bot_iff_isEmpty _).2 inferInstance
    rw [this]; simp
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hz
  have hm2 : 2 ≤ m := by
    have := h x₀ hx₀
    rw [← hm] at this
    have hxt : height x₀ ≠ ⊤ := by
      intro ht; rw [ht] at this; simp at this
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hxt
    rw [← ha] at this
    have : a + 2 ≤ m := by exact_mod_cast this
    omega
  have h' : topologicalKrullDim F ≤ (((m - 2 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    refine topologicalKrullDim_le_of_forall_closure hF fun x hx => ?_
    rw [topologicalKrullDim_closure_singleton_eq_height]
    have hx' := h x hx
    rw [← hm] at hx'
    have hxt : height x ≠ ⊤ := by
      intro ht; rw [ht] at hx'; simp at hx'
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hxt
    rw [← ha] at hx' ⊢
    have : a + 2 ≤ m := by exact_mod_cast hx'
    exact WithBot.coe_le_coe.2 (by exact_mod_cast (by omega : a ≤ m - 2))
  rw [← hm]
  generalize topologicalKrullDim F = d at h' ⊢
  induction d using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact absurd h' (by simp)
    | coe a =>
      have : a ≤ m - 2 := by exact_mod_cast WithBot.coe_le_coe.1 h'
      have key : ((a : ℕ∞) + 2 : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast (by omega : a + 2 ≤ m)
      simpa using WithBot.coe_le_coe.2 key

end KLOS.HP647.Leaf

end
