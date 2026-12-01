module

public import Mathlib

/-!
# Every permutation of a finite type is a product of two involutions
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.A

open Equiv

/-- Two involutions with supports inside `supp w`. -/
@[expose] def TwoInvol {α : Type*} (w : Perm α) : Prop :=
  ∃ s t : Perm α, (∀ x, s (s x) = x) ∧ (∀ x, t (t x) = x) ∧ w = s * t ∧
    (∀ x, w x = x → s x = x ∧ t x = x)

theorem twoInvol_cycle {α : Type*} [Fintype α] [DecidableEq α] (c : Perm α) (hc : c.IsCycle) :
    TwoInvol c := by
  classical
  have hc' := hc
  obtain ⟨x₀, hx₀, -⟩ := hc'
  set N : ℕ := c.support.card with hN
  have hN2 : 2 ≤ N := hc.two_le_card_support
  -- membership in the same orbit
  have key : ∀ k j : ℤ, (c ^ k) x₀ = (c ^ j) x₀ ↔ (N : ℤ) ∣ k - j := by
    intro k j
    have h1 : (c ^ k) x₀ = (c ^ j) x₀ ↔ (c ^ (k - j)) x₀ = x₀ := by
      constructor
      · intro h
        have := congrArg (c ^ (-j)) h
        rw [← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add, ← zpow_add] at this
        simpa [add_comm, sub_eq_add_neg] using this
      · intro h
        have := congrArg (c ^ j) h
        rw [← Perm.mul_apply, ← zpow_add] at this
        simpa [sub_add_cancel] using this
    rw [h1, Perm.cycle_zpow_mem_support_iff hc hx₀]
    exact (Int.dvd_iff_emod_eq_zero).symm
  have hsupp : ∀ j : ℤ, c ((c ^ j) x₀) ≠ (c ^ j) x₀ := by
    intro j h
    have h2 : (c ^ (1 + j)) x₀ = (c ^ j) x₀ := by
      rw [zpow_one_add, Perm.mul_apply]; exact h
    have h3 := (key _ _).mp h2
    have h4 : (N : ℤ) ∣ 1 := by simpa using h3
    have := Int.eq_one_of_dvd_one (by positivity) h4
    omega
  -- the reflection
  have hrep : ∀ y, c y ≠ y → ∃ k : ℤ, (c ^ k) x₀ = y := fun y hy => hc.exists_zpow_eq hx₀ hy
  let r : α → α := fun y => if hy : c y ≠ y then (c ^ (-(Classical.choose (hrep y hy)))) x₀ else y
  have hr : ∀ j : ℤ, r ((c ^ j) x₀) = (c ^ (-j)) x₀ := by
    intro j
    have hy := hsupp j
    simp only [r, dif_pos hy]
    have hk := Classical.choose_spec (hrep ((c ^ j) x₀) hy)
    have hh := (key _ _).mp hk
    have h2 : (c ^ (-(Classical.choose (hrep ((c ^ j) x₀) hy)))) x₀ = (c ^ (-j)) x₀ := by
      rw [key]
      have : (-(Classical.choose (hrep ((c ^ j) x₀) hy)) - -j) =
          -(Classical.choose (hrep ((c ^ j) x₀) hy) - j) := by ring
      rw [this, dvd_neg]; exact hh
    exact h2
  have hfix : ∀ y, c y = y → r y = y := by
    intro y hy; simp [r, hy]
  have hmove : ∀ y, c y ≠ y → ∃ j : ℤ, y = (c ^ j) x₀ := by
    intro y hy; obtain ⟨k, hk⟩ := hrep y hy; exact ⟨k, hk.symm⟩
  have hrr : ∀ y, r (r y) = y := by
    intro y
    by_cases hy : c y = y
    · rw [hfix y hy, hfix y hy]
    · obtain ⟨j, rfl⟩ := hmove y hy
      rw [hr, hr]; simp
  have hrc : ∀ y, r (c y) = c⁻¹ (r y) := by
    intro y
    by_cases hy : c y = y
    · rw [hy, hfix y hy]; exact (Perm.inv_eq_iff_eq.mpr hy.symm).symm
    · obtain ⟨j, rfl⟩ := hmove y hy
      have : c ((c ^ j) x₀) = (c ^ (1 + j)) x₀ := by rw [zpow_one_add, Perm.mul_apply]
      rw [this, hr, hr, eq_comm, Perm.inv_eq_iff_eq, ← Perm.mul_apply, ← zpow_one_add]
      congr 2; ring
  let s : Perm α := Function.Involutive.toPerm r hrr
  refine ⟨s, s * c, hrr, ?_, ?_, ?_⟩
  · intro y
    show r (c (r (c y))) = y
    rw [hrc, hrr]; simp
  · ext y
    show c y = r (r (c y))
    rw [hrr]
  · intro y hy
    refine ⟨hfix y hy, ?_⟩
    show r (c y) = y
    rw [hy, hfix y hy]

theorem twoInvol_all {α : Type*} [Finite α] [DecidableEq α] (w : Perm α) : TwoInvol w := by
  classical
  haveI : Fintype α := Fintype.ofFinite α
  refine Perm.cycle_induction_on (fun σ => TwoInvol σ) w ?_ ?_ ?_
  · exact ⟨1, 1, fun x => rfl, fun x => rfl, by simp, fun x _ => ⟨rfl, rfl⟩⟩
  · exact fun σ hσ => twoInvol_cycle σ hσ
  · rintro σ τ hdisj hσ ⟨s₁, t₁, hs₁, ht₁, hσe, hσs⟩ ⟨s₂, t₂, hs₂, ht₂, hτe, hτs⟩
    -- supports: s₁,t₁ ⊆ supp σ ; s₂,t₂ ⊆ supp τ
    have hd : ∀ x, σ x = x ∨ τ x = x := hdisj
    have cm : ∀ (a b : Perm α), (∀ x, a x = x ∨ b x = x) → a * b = b * a := fun a b h =>
      Perm.Disjoint.commute h
    have d12 : ∀ x, s₁ x = x ∨ s₂ x = x := fun x => by
      rcases hd x with h | h
      · exact Or.inl (hσs x h).1
      · exact Or.inr (hτs x h).1
    have d1t2 : ∀ x, s₁ x = x ∨ t₂ x = x := fun x => by
      rcases hd x with h | h
      · exact Or.inl (hσs x h).1
      · exact Or.inr (hτs x h).2
    have dt1s2 : ∀ x, t₁ x = x ∨ s₂ x = x := fun x => by
      rcases hd x with h | h
      · exact Or.inl (hσs x h).2
      · exact Or.inr (hτs x h).1
    have dt12 : ∀ x, t₁ x = x ∨ t₂ x = x := fun x => by
      rcases hd x with h | h
      · exact Or.inl (hσs x h).2
      · exact Or.inr (hτs x h).2
    have c12 := cm _ _ d12
    have c1t2 := cm _ _ d1t2
    have ct1s2 := cm _ _ dt1s2
    have ct12 := cm _ _ dt12
    refine ⟨s₁ * s₂, t₁ * t₂, ?_, ?_, ?_, ?_⟩
    · intro x
      have : (s₁ * s₂) * (s₁ * s₂) = 1 := by
        calc (s₁ * s₂) * (s₁ * s₂) = s₁ * (s₂ * s₁) * s₂ := by group
          _ = s₁ * (s₁ * s₂) * s₂ := by rw [← c12]
          _ = (s₁ * s₁) * (s₂ * s₂) := by group
          _ = 1 := by
            have e1 : s₁ * s₁ = 1 := by ext y; exact hs₁ y
            have e2 : s₂ * s₂ = 1 := by ext y; exact hs₂ y
            rw [e1, e2, one_mul]
      exact congrArg (fun p : Perm α => p x) this
    · intro x
      have : (t₁ * t₂) * (t₁ * t₂) = 1 := by
        calc (t₁ * t₂) * (t₁ * t₂) = t₁ * (t₂ * t₁) * t₂ := by group
          _ = t₁ * (t₁ * t₂) * t₂ := by rw [← ct12]
          _ = (t₁ * t₁) * (t₂ * t₂) := by group
          _ = 1 := by
            have e1 : t₁ * t₁ = 1 := by ext y; exact ht₁ y
            have e2 : t₂ * t₂ = 1 := by ext y; exact ht₂ y
            rw [e1, e2, one_mul]
      exact congrArg (fun p : Perm α => p x) this
    · rw [hσe, hτe]
      calc s₁ * t₁ * (s₂ * t₂) = s₁ * (t₁ * s₂) * t₂ := by group
        _ = s₁ * (s₂ * t₁) * t₂ := by rw [← ct1s2]
        _ = (s₁ * s₂) * (t₁ * t₂) := by group
    · intro x hx
      have hx' : σ x = x ∧ τ x = x := by
        have hx2 : σ (τ x) = x := hx
        rcases hd x with h | h
        · refine ⟨h, ?_⟩
          apply σ.injective
          rw [hx2, h]
        · refine ⟨?_, h⟩
          rw [h] at hx2; exact hx2
      obtain ⟨h1, h2⟩ := hx'
      obtain ⟨a1, a2⟩ := hσs x h1
      obtain ⟨b1, b2⟩ := hτs x h2
      exact ⟨by simp [Perm.mul_apply, a1, b1], by simp [Perm.mul_apply, a2, b2]⟩

end NikolovSegal.Quasisimple.LargeField.A
