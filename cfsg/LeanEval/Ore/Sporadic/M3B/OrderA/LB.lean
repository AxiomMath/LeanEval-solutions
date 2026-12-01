module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Prod

/-!
# M-3B P9: an orbit-stabiliser lower bound

If `h : Fin s → Γ` lies in `K` and the "key" `act (h k)` is injective, and `S ≤ K` does not change the
key (`act (g * σ) = act g`), then `s * |S| ≤ |K|`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

theorem card_lb {Γ V : Type*} [Group Γ] (K S : Subgroup Γ) (hSK : S ≤ K) [Finite K]
    (act : Γ → V) (hact : ∀ g, ∀ σ ∈ S, act (g * σ) = act g)
    (s : ℕ) (h : Fin s → Γ) (hK : ∀ k, h k ∈ K) (hinj : Function.Injective fun k => act (h k)) :
    s * Nat.card S ≤ Nat.card K := by
  let f : Fin s × S → K := fun p => ⟨h p.1 * p.2, K.mul_mem (hK p.1) (hSK p.2.2)⟩
  have hf : Function.Injective f := by
    rintro ⟨k, σ⟩ ⟨l, τ⟩ e
    have e' : h k * σ = h l * τ := congrArg Subtype.val e
    have hkl : k = l := by
      apply hinj
      have := congrArg act e'
      rwa [hact _ _ σ.2, hact _ _ τ.2] at this
    subst hkl
    have : σ = τ := Subtype.ext (mul_left_cancel e')
    rw [this]
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_prod, Nat.card_fin] at this

end CFSG.LeanEval.Ore.M3B
