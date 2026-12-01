module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Sign of a permutation via cycle orbits

The sign of a permutation `σ` equals `(-1)^(card α - number of cycles)`, expressed via the quotient by the same-cycle relation.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every orbit is either a nontrivial cycle factor or a single fixed point. -/
theorem card_sameCycle_quotient (σ : Perm α) :
    Nat.card (Quotient (SameCycle.setoid σ)) =
      σ.cycleFactorsFinset.card + Nat.card (Function.fixedPoints (σ : α → α)) := by
  classical
  let C := {c : Perm α // c ∈ σ.cycleFactorsFinset}
  let X := Function.fixedPoints (σ : α → α)
  choose b hb using fun c : C ↦ (mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
  have hbσ (c : C) : σ (b c) ≠ b c :=
    mem_support.mp (mem_cycleFactorsFinset_support_le c.prop (hb c))
  have hbcycle (c : C) : σ.cycleOf (b c) = (c : Perm α) :=
    (cycle_is_cycleOf (hb c) c.prop).symm
  let φ : C ⊕ X → Quotient (SameCycle.setoid σ) :=
    Sum.elim (fun c ↦ Quotient.mk _ (b c)) (fun x ↦ Quotient.mk _ (x : α))
  have hinj : Function.Injective φ := by
    rintro (c | x) (d | y) h
    · have he := (Quotient.exact h).cycleOf_eq
      rw [hbcycle, hbcycle] at he
      exact congrArg Sum.inl (Subtype.ext he)
    · have he := (Quotient.exact h).eq_of_right y.prop
      exfalso
      exact hbσ c (by rw [he]; exact y.prop)
    · have he := (Quotient.exact h.symm).eq_of_right x.prop
      exfalso
      exact hbσ d (by rw [he]; exact x.prop)
    · exact congrArg Sum.inr (Subtype.ext ((Quotient.exact h).eq_of_left x.prop))
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      by_cases hx : σ x = x
      · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
      · let c : C := ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr
          (mem_support.mpr hx)⟩
        refine ⟨Sum.inl c, Quotient.sound ?_⟩
        exact ((mem_support_cycleOf_iff' hx).mp (hb c)).symm
  calc
    Nat.card (Quotient (SameCycle.setoid σ)) = Nat.card (C ⊕ X) :=
      (Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)).symm
    _ = σ.cycleFactorsFinset.card + Nat.card (Function.fixedPoints (σ : α → α)) := by
      simp [Nat.card_eq_fintype_card, C, X]

/-- Counting all cycles includes the fixed points omitted by `cycleType`. -/
theorem card_sameCycle_quotient_eq_cycleType (σ : Perm α) :
    Nat.card (Quotient (SameCycle.setoid σ)) =
      σ.cycleType.card + (Nat.card α - σ.cycleType.sum) := by
  rw [card_sameCycle_quotient, Nat.card_eq_fintype_card, σ.card_fixedPoints]
  simp [σ.cycleType_def, Nat.card_eq_fintype_card]

/-- The sign-orbit relation with no natural subtraction in the exponent. -/
theorem sign_mul_neg_one_pow_card_sameCycle (σ : Perm α) :
    sign σ * (-1 : ℤˣ) ^ Nat.card (Quotient (SameCycle.setoid σ)) =
      (-1 : ℤˣ) ^ Nat.card α := by
  rw [sign_of_cycleType, card_sameCycle_quotient_eq_cycleType, ← pow_add]
  have hsum : σ.cycleType.sum ≤ Nat.card α := by
    simpa only [Nat.card_eq_fintype_card] using sum_cycleType_le σ
  have he : σ.cycleType.sum + σ.cycleType.card +
      (σ.cycleType.card + (Nat.card α - σ.cycleType.sum)) =
      Nat.card α + 2 * σ.cycleType.card := by omega
  rw [he, pow_add, pow_mul]
  simp

/-- Integer-valued form of the sign-orbit product identity. -/
theorem sign_int_mul_neg_one_pow_card_sameCycle (σ : Perm α) :
    (sign σ : ℤ) * (-1 : ℤ) ^ Nat.card (Quotient (SameCycle.setoid σ)) =
      (-1 : ℤ) ^ Nat.card α := by
  have h := congrArg (fun u : ℤˣ ↦ (u : ℤ)) (sign_mul_neg_one_pow_card_sameCycle σ)
  simpa using h

/-- The sign of a finite permutation is minus one to its size minus its number
of cycle orbits, counting fixed points as cycles. -/
theorem sign_eq_neg_one_pow_card_sub_card_sameCycle (σ : Perm α) :
    sign σ = (-1 : ℤˣ) ^
      (Nat.card α - Nat.card (Quotient (SameCycle.setoid σ))) := by
  have hle : Nat.card (Quotient (SameCycle.setoid σ)) ≤ Nat.card α :=
    Nat.card_le_card_of_surjective (Quotient.mk (SameCycle.setoid σ)) Quotient.mk_surjective
  have hpow : (-1 : ℤˣ) ^ (Nat.card α - Nat.card (Quotient (SameCycle.setoid σ))) *
      (-1 : ℤˣ) ^ Nat.card (Quotient (SameCycle.setoid σ)) = (-1 : ℤˣ) ^ Nat.card α := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  exact mul_right_cancel ((sign_mul_neg_one_pow_card_sameCycle σ).trans hpow.symm)

end ChowlaAndTwinPrimeOverFqT
