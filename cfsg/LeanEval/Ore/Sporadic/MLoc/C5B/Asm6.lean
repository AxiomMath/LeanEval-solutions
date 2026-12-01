module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Asm5

/-!
# C(5B), assembly VI: `|C(z)| = 5^7·1209600` from data, in terms of an ambient group
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {X : Type*} [Group X]

/-- The centraliser of `s` inside the subgroup `S` has the same cardinality as `S ⊓ C_X(s)`. -/
theorem card_centralizer_sub (S : Subgroup X) (s : X) (hs : s ∈ S) :
    Nat.card (Subgroup.centralizer ({(⟨s, hs⟩ : S)} : Set S)) =
      Nat.card ↥(S ⊓ Subgroup.centralizer ({s} : Set X)) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨(x.1 : X), x.1.2, by
        refine Subgroup.mem_centralizer_singleton_iff.2 ?_
        exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 x.2)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
        refine Subgroup.mem_centralizer_singleton_iff.2 ?_
        exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 y.2.2)⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }

/-- Two-element version of `card_centralizer_sub`: `C_S(s) ⊓ C_S(t)` versus `S ⊓ C_X(s) ⊓ C_X(t)`. -/
theorem card_centralizer_sub2 (S : Subgroup X) (s t : X) (hs : s ∈ S) (ht : t ∈ S) :
    Nat.card ↥(Subgroup.centralizer ({(⟨s, hs⟩ : S)} : Set S) ⊓
        Subgroup.centralizer ({(⟨t, ht⟩ : S)} : Set S)) =
      Nat.card ↥(S ⊓ Subgroup.centralizer ({s} : Set X) ⊓ Subgroup.centralizer ({t} : Set X)) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨(x.1 : X), ⟨x.1.2, by
        refine Subgroup.mem_centralizer_singleton_iff.2 ?_
        exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 x.2.1)⟩, by
        refine Subgroup.mem_centralizer_singleton_iff.2 ?_
        exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 x.2.2)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1.1⟩, ⟨by
        refine Subgroup.mem_centralizer_singleton_iff.2 ?_
        exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 y.2.1.2), by
        refine Subgroup.mem_centralizer_singleton_iff.2 ?_
        exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 y.2.2)⟩⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }

end CFSG.LeanEval.Ore.M.C5B
