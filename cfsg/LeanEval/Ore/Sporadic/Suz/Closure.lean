module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# Orbit bounds from invariant sets

If a finite set `S` is mapped into itself by every generator of a subgroup of `Perm (Fin n)`, then
it is mapped into itself by the whole subgroup.
-/

public section

namespace CFSG.LeanEval.Ore.SuzS

open Equiv

theorem perm_inv_maps {n : ℕ} (σ : Perm (Fin n)) (S : Finset (Fin n)) (h : ∀ x ∈ S, σ x ∈ S) :
    ∀ x ∈ S, σ⁻¹ x ∈ S := by
  classical
  have himg : S.image σ ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact h x hx
  have hcard : (S.image σ).card = S.card := Finset.card_image_of_injective _ σ.injective
  have heq : S.image σ = S := Finset.eq_of_subset_of_card_le himg (by rw [hcard])
  intro x hx
  have : x ∈ S.image σ := by rw [heq]; exact hx
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 this
  have : σ⁻¹ x = y := by rw [← hyx]; simp
  rw [this]; exact hy

theorem closure_maps {n : ℕ} (T : Set (Perm (Fin n))) (S : Finset (Fin n))
    (h : ∀ s ∈ T, ∀ x ∈ S, s x ∈ S) : ∀ g ∈ Subgroup.closure T, ∀ x ∈ S, g x ∈ S := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact h s hs
  | one => intro x hx; simpa using hx
  | mul a b _ _ ha hb =>
    intro x hx
    simpa using ha _ (hb x hx)
  | inv a _ ha =>
    exact perm_inv_maps a S ha

end CFSG.LeanEval.Ore.SuzS
