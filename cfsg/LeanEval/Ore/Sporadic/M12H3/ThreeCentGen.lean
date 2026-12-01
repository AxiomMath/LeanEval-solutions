module

public import LeanEval.Ore.Sporadic.M12H3.Native

public section

namespace CFSG.LeanEval.Ore.M12H3

open CFSG.GH74.M12.Hyp Subgroup

/-- Transport of the order-3 centraliser dichotomy of native `M12` to any subgroup `K` of any
group `G` that is isomorphic to `M12` (e.g. a conjugate of `m12K`). -/
theorem three_cent_of_mulEquiv {G : Type*} [Group G] (K : Subgroup G) (e : K ≃* G12)
    (y : G) (hyK : y ∈ K) (hy : orderOf y = 3) :
    Nat.card ↥(K ⊓ centralizer ({y} : Set G)) = 54 ∨
      Nat.card ↥(K ⊓ centralizer ({y} : Set G)) = 36 := by
  set yk : K := ⟨y, hyK⟩ with hyk
  have hord : orderOf (e yk) = 3 := by
    rw [MulEquiv.orderOf_eq e yk, ← hy, ← Subgroup.orderOf_coe yk]
  have hcard : Nat.card ↥(K ⊓ centralizer ({y} : Set G)) =
      Nat.card (centralizer ({e yk} : Set G12)) := by
    refine Nat.card_congr
      { toFun := fun z => ⟨e ⟨z.1, (mem_inf.1 z.2).1⟩, ?_⟩
        invFun := fun w => ⟨((e.symm w : K) : G), ?_⟩
        left_inv := fun z => ?_
        right_inv := fun w => ?_ }
    · rw [mem_centralizer_singleton_iff]
      have hz := mem_centralizer_singleton_iff.1 (mem_inf.1 z.2).2
      rw [← map_mul, ← map_mul]
      congr 1
      exact Subtype.ext hz
    · refine mem_inf.2 ⟨(e.symm w).2, ?_⟩
      have hw := mem_centralizer_singleton_iff.1 w.2
      rw [mem_centralizer_singleton_iff]
      have := congrArg e.symm hw
      rw [map_mul, map_mul, e.symm_apply_apply] at this
      exact congrArg Subtype.val this
    · apply Subtype.ext
      simp
    · apply Subtype.ext
      simp
  rw [hcard]
  exact three_cent_native _ hord

end CFSG.LeanEval.Ore.M12H3

end
