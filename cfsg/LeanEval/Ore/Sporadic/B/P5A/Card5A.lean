module

public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFive
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFiveCentA
public import LeanEval.Ore.Sporadic.B.P5A.Card
public import LeanEval.Ore.Sporadic.B.P5A.HSOrder
public import LeanEval.Ore.Sporadic.B.P5AOrd.Order

/-!
# P5A-0: `|C_B(sFiveA)| = 443520000 = 5 · |HS:2|`
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Dickson.I271
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance

theorem card_centralizer_sFiveA :
    Nat.card ↥(Subgroup.centralizer ({sFiveA} : Set B)) = 443520000 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨E, hEC, ⟨eE⟩⟩ := tabBFiveAHS_of_cert
  have hC : Nat.card ↥(Subgroup.centralizer ({sFiveA} : Set B)) < 665280000 :=
    TabBFiveCent.tabBFiveACard_holds
  have hq := P5AOrd.gTwoM_pow_five_mem_centralizer
  have hq14 := P5AOrd.orderOf_gTwoM_pow_five
  have h14 : ∀ x : ↥E, orderOf x ≠ 14 := @HS.NoOrder14.of_equiv ↥E CFSG.Blueprint.NativeSporadic.HS _ _ eE HS.noOrder14_HS
  have h5 := orderOf_sFiveA
  exact @card_centralizer_of_order_fourteen B _ _ sFiveA h5 E hEC eE hC _ hq hq14 h14

end CFSG.LeanEval.Ore.P5A
