module

public import Mathlib
public import CFSG.ClassicalGroups.Unitary.Form

/-!
# The fixed subfield of a unitary involution (node `lfU-field`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F}

/-- The fixed subfield of `σ`. -/
@[expose] def fixSub (σ : F ≃+* F) : Subfield F :=
  (σ : F →+* F).eqLocusField (RingHom.id F)

theorem mem_fixSub {x : F} : x ∈ fixSub σ ↔ σ x = x := Iff.rfl

theorem finrank_fixSub (hσ : IsUnitaryInvolution σ) [Finite F] :
    Module.finrank (fixSub σ) F = 2 := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  let G : Subgroup (F ≃+* F) := Subgroup.zpowers σ
  have hord : orderOf σ = 2 := by
    apply orderOf_eq_prime
    · ext x; exact hσ.invol x
    · intro h
      obtain ⟨c, hc⟩ := hσ.exists_ne
      exact hc (by simpa using congrArg (fun f : F ≃+* F => f c) h)
  haveI : Finite G := by
    have : IsOfFinOrder σ := orderOf_pos_iff.mp (by rw [hord]; norm_num)
    exact finite_zpowers.mpr this
  haveI : Fintype G := Fintype.ofFinite G
  have hG : FixedPoints.subfield G F = fixSub σ := by
    ext x
    change (∀ g : G, g • x = x) ↔ σ x = x
    constructor
    · intro h; exact h ⟨σ, Subgroup.mem_zpowers σ⟩
    · intro h g
      obtain ⟨g, hg⟩ := g
      show g x = x
      have key : ∀ g ∈ Subgroup.closure ({σ} : Set (F ≃+* F)), g x = x := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem y hy => rw [Set.mem_singleton_iff] at hy; rw [hy]; exact h
        | one => rfl
        | mul y z _ _ hy hz => exact (congrArg y hz).trans hy
        | inv y _ hy =>
          have := congrArg (⇑y⁻¹) hy
          have e : (y⁻¹) (y x) = x := by simp
          rw [e] at this
          exact this.symm
      have hg' : g ∈ Subgroup.zpowers σ := hg
      rw [Subgroup.zpowers_eq_closure] at hg'
      exact key g hg'
  have h := FixedPoints.finrank_eq_card G F
  rw [hG] at h
  rw [h]
  rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hord]

end NikolovSegal.Quasisimple.LargeField.U
