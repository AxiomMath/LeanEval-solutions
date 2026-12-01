module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# M3B P13: centralizer bound for an extension

`H` a subgroup of `G`, `θ : H →* K` with kernel `N ≤ H`: for `t ∈ H`,
`|C_H(t)| ≤ |C_K(θ t)| · |N ∩ C_G(t)|`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open Subgroup

theorem card_cent_le_of_hom {G K : Type*} [Group G] [Group K] [Finite G] [Finite K]
    (H N : Subgroup G) (θ : H →* K) (hker : ∀ h : H, θ h = 1 ↔ (h : G) ∈ N) (t : H) :
    Nat.card (centralizer ({t} : Set H)) ≤
      Nat.card (centralizer ({θ t} : Set K)) * Nat.card ↥(N ⊓ centralizer ({(t : G)} : Set G)) := by
  set C := centralizer ({t} : Set H) with hC
  let φ : C →* centralizer ({θ t} : Set K) :=
    { toFun := fun c => ⟨θ (c : H), by
        rw [mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        have := mem_centralizer_iff.1 c.2 t rfl
        show θ t * θ (c : H) = θ (c : H) * θ t
        rw [← map_mul, ← map_mul, this]⟩
      map_one' := by apply Subtype.ext; exact map_one θ
      map_mul' := fun a b => by apply Subtype.ext; exact map_mul θ (a : H) (b : H) }
  have h1 : Nat.card C = Nat.card φ.range * Nat.card φ.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
  have h2 : Nat.card φ.range ≤ Nat.card (centralizer ({θ t} : Set K)) :=
    Nat.card_le_card_of_injective (fun x => x.1) Subtype.val_injective
  have h3 : Nat.card φ.ker ≤ Nat.card ↥(N ⊓ centralizer ({(t : G)} : Set G)) := by
    refine Nat.card_le_card_of_injective
      (fun c => ⟨((c.1 : C) : H), ?_⟩) ?_
    · refine mem_inf.2 ⟨(hker _).1 ?_, ?_⟩
      · have := c.2
        rw [MonoidHom.mem_ker] at this
        exact congrArg Subtype.val this
      · rw [mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        have := mem_centralizer_iff.1 c.1.2 t rfl
        exact congrArg Subtype.val this
    · intro a b hab
      have h := congrArg Subtype.val hab
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact h
  rw [h1]
  exact Nat.mul_le_mul h2 h3

end CFSG.LeanEval.Ore.M3B
