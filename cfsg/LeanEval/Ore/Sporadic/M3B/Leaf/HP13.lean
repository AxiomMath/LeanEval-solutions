module

public import LeanEval.Ore.Sporadic.M3B.Rho
public import LeanEval.Ore.Sporadic.M3B.BridgeHolds
public import LeanEval.Ore.Sporadic.M3B.StepZW
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbFinal

/-!
# M-3B leaf `leaf_hP13`

`|C_H0(zH0)| ≤ 3 |rhoH0.range|` (input of `KerQ.ker_rhoH0`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated

/-- `|C_H0(zH0)| ≤ 3 |rhoH0.range|` (input of `KerQ.ker_rhoH0`). -/
theorem leaf_hP13 :
    Nat.card ↥(Subgroup.centralizer
      ({(⟨zH0, zH0_mem bridge_holds⟩ : H0)} : Set H0)) ≤ 3 * Nat.card rhoH0.range := by
  have h1 := card_centralizer_zH0_le bridge_holds
  have h2 := card_rhoH0_range
  refine le_trans ?_ (h1.trans (le_of_eq (by omega)))
  refine Nat.card_le_card_of_injective
    (fun g => (⟨(g : H0).1, ?_⟩ :
      ↥(Subgroup.centralizer ({zH0} : Set Gmat) ⊓ Subgroup.centralizer ({tbw} : Set Gmat)))) ?_
  · refine Subgroup.mem_inf.2 ⟨?_, (g : H0).2.2⟩
    have := Subgroup.mem_centralizer_iff.1 g.2 ⟨zH0, zH0_mem bridge_holds⟩ rfl
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have h3 := congrArg Subtype.val this
    simp only [Subgroup.coe_mul] at h3
    exact h3
  · intro a b hab
    have h3 := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext h3)

end CFSG.LeanEval.Ore.M3B
