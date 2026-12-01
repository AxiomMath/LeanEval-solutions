module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

/-- centralisers of corresponding elements under a group isomorphism have the same order -/
theorem card_centralizer_equiv {G H : Type*} [Group G] [Group H] (ψ : G ≃* H) (x : G) :
    Nat.card (Subgroup.centralizer ({ψ x} : Set H)) = Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  refine Nat.card_congr
    { toFun := fun y => ⟨ψ.symm y.1, ?_⟩
      invFun := fun g => ⟨ψ g.1, ?_⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun g => Subtype.ext (by simp) }
  · have := Subgroup.mem_centralizer_singleton_iff.1 y.2
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    apply ψ.injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    exact this
  · have := Subgroup.mem_centralizer_singleton_iff.1 g.2
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    rw [← map_mul, ← map_mul, this]

/-- An isomorphism `ψ : G ≃* H` carries the centraliser order of `x` to that of `ψ x`: if `ψ x = y` and `x` has centraliser of cardinality `n`, so does `y`. -/
theorem cent_transfer {G H : Type*} [Group G] [Group H] (ψ : G ≃* H) (x : G) (y : H) (hy : ψ x = y)
    (n : ℕ) (hn : Nat.card (Subgroup.centralizer ({x} : Set G)) = n) :
    Nat.card (Subgroup.centralizer ({y} : Set H)) = n := by
  subst hy
  rw [card_centralizer_equiv, hn]

end CFSG.LeanEval.Ore.Fi23S.Asm
