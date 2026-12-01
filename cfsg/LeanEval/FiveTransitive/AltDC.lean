module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.MaximalSubgroups
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.Tactic.Linarith

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction
open scoped Pointwise

/-- The "double coset" property: `A_m` acts 2-transitively on the cosets of `K`, i.e. any two elements
of `A_m` outside `K` lie in the same `(K, K)`-double coset. -/
@[expose] def AltDC {m : ℕ} (K : Subgroup (Perm (Fin m))) : Prop :=
  ∀ g₁ ∈ alternatingGroup (Fin m), ∀ g₂ ∈ alternatingGroup (Fin m), g₁ ∉ K → g₂ ∉ K →
    ∃ k₁ ∈ K, ∃ k₂ ∈ K, g₂ = k₁ * g₁ * k₂

theorem AltDC.coatom {m : ℕ} {K L : Subgroup (Perm (Fin m))} (hDC : AltDC K) (hKL : K ≤ L)
    (hL : L ≤ alternatingGroup (Fin m)) : L = K ∨ L = alternatingGroup (Fin m) := by
  by_cases h : L ≤ K
  · exact Or.inl (le_antisymm h hKL)
  · right
    obtain ⟨g, hgL, hgK⟩ := SetLike.not_le_iff_exists.mp h
    refine le_antisymm hL ?_
    intro g2 hg2
    by_cases h2 : g2 ∈ K
    · exact hKL h2
    · obtain ⟨k₁, hk₁, k₂, hk₂, e⟩ := hDC g (hL hgL) g2 hg2 hgK h2
      rw [e]
      exact L.mul_mem (L.mul_mem (hKL hk₁) hgL) (hKL hk₂)

/-- If `K` fixes a point and satisfies `AltDC` then `K` is the point stabiliser in `A_m`. -/
theorem AltDC.card_of_fixed {m : ℕ} (hm : 12 ≤ m) {K : Subgroup (Perm (Fin m))}
    (hKA : K ≤ alternatingGroup (Fin m)) (hDC : AltDC K) (p : Fin m) (hp : ∀ k ∈ K, k p = p) :
    Nat.card K * m = Nat.card (alternatingGroup (Fin m)) := by
  classical
  have h3 : 3 ≤ Nat.card (Fin m) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  haveI hpre : IsPreprimitive (alternatingGroup (Fin m)) (Fin m) :=
    alternatingGroup.isPreprimitive_of_three_le_card (α := Fin m) h3
  haveI : IsPretransitive (alternatingGroup (Fin m)) (Fin m) := hpre.toIsPretransitive
  set Kp : Subgroup (Perm (Fin m)) :=
    alternatingGroup (Fin m) ⊓ stabilizer (Perm (Fin m)) p with hKp
  have hKKp : K ≤ Kp := fun k hk => ⟨hKA hk, hp k hk⟩
  have hKpA : Kp ≤ alternatingGroup (Fin m) := inf_le_left
  have hne : Kp ≠ alternatingGroup (Fin m) := by
    intro h
    obtain ⟨q, hq⟩ : ∃ q : Fin m, q ≠ p := by
      have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
      exact exists_ne p
    obtain ⟨g, hg⟩ := exists_smul_eq (alternatingGroup (Fin m)) p q
    have hgK : (g : Perm (Fin m)) ∈ Kp := by rw [h]; exact g.2
    have : (g : Perm (Fin m)) p = p := hgK.2
    apply hq
    rw [← hg]
    exact this
  have hKeq : Kp = K := (hDC.coatom hKKp hKpA).resolve_right hne
  have hcard : Nat.card K = Nat.card (stabilizer (alternatingGroup (Fin m)) p) := by
    rw [← hKeq]
    refine Nat.card_congr ⟨fun k => ⟨⟨k.1, k.2.1⟩, k.2.2⟩, fun k => ⟨k.1.1, k.1.2, k.2⟩, ?_, ?_⟩
    · intro k; rfl
    · intro k; rfl
  rw [hcard, mul_comm]
  have := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (alternatingGroup (Fin m)) p
  rw [MulAction.orbit_eq_univ] at this
  simp only [← Nat.card_eq_fintype_card, Nat.card_univ] at this
  simpa using this

end CFSG.Applications.LeanEval.FiveTransitive
