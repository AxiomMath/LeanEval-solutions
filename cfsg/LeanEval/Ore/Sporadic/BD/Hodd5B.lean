module

public import LeanEval.Ore.Sporadic.BD.Inputs
public import LeanEval.Ore.Sporadic.BD.P5BInputs
public import LeanEval.Ore.Sporadic.B5B.Rest
public import LeanEval.Ore.Sporadic.B5B.No7

/-!
# Baby Monster: `hodd5B` modulo `P5BInputs`

Splits on `25 ∣ o(g) ∧ 2 ∣ o(g)` (vacuous by `NoOrderFifty B`, `B5B.hodd5B_b2`) and otherwise uses
`B5B.hodd5B_rest'`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint.NativeSporadic CFSG.Monster.Generated
open CFSG.LeanEval.Ore.M.C5B CFSG.LeanEval.Ore.M.C5B.Gmat

/-- `hodd5B` (same statement as `BD.hodd5B`), modulo the sorried inputs of `BD/P5BInputs.lean`. -/
theorem hodd5B_proved : ∀ g ∈ Subgroup.centralizer ({CFSG.Monster.B.Pinned.zFive} : Set B),
    CFSG.Monster.B.Pinned.zFive ∈ Subgroup.zpowers g →
    ¬ 3 ∣ orderOf g → (¬ ∃ k, orderOf g = 5 ^ k) →
      (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) zB) → g ∈ commutatorSet B := by
  intro g hg hz h3 h5 hB
  haveI : Finite Gmat := finite_Gmat'
  by_cases h : 25 ∣ orderOf g ∧ orderOf g % 2 = 0
  · exact CFSG.LeanEval.Ore.B5B.hodd5B_b2 P5B.noOrderFifty_B _ (fun _ => True) g hg hz h.1 h.2 trivial
  · have hFL := CFSG.LeanEval.Ore.M.C5B.B5B.fiveLift_holds
    have hNo7 := CFSG.LeanEval.Ore.M.C5B.B5B.not_seven_dvd_card_C_B_zFive hFL card_centralizer_gz
      card_inf_gz_gw Id.isConj_vp_xGmat P5B.hnot7_Cvpp
    exact CFSG.LeanEval.Ore.M.C5B.B5B.hodd5B_rest' zB hNo7 card_inf_gz_gw card_centralizer_gz
      Id.isConj_vp_xGmat hFL P5B.witness_proved g hg hz h3 h5 hB h

end CFSG.LeanEval.Ore.BD
