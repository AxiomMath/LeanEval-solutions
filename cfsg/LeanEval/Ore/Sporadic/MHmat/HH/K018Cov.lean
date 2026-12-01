module

public import LeanEval.Ore.Sporadic.MHmat.HH.K018Data
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk0
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk1
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk2
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk3
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk4
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk5
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk6
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk7
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk8
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk9
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk10
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk11
public import LeanEval.Ore.Sporadic.MHmat.HH.K018Chk12
public import LeanEval.Ore.Sporadic.MHmat.MTable

/-! M H-Hmat, Co1 class 18: `covered`. -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M.Hmat.K018

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.M CFSG.Monster CFSG.Monster.Generated CFSG.Blueprint CFSG.Monster.Existence

theorem hpre : ∀ j : Fin 24, (XData.WtT gTM qTM iTM iiTM x y (pre j).1 (pre j).2).1 = 2 ^ (j : ℕ) := by
    intro j; fin_cases j
    · exact hpre_0
    · exact hpre_1
    · exact hpre_2
    · exact hpre_3
    · exact hpre_4
    · exact hpre_5
    · exact hpre_6
    · exact hpre_7
    · exact hpre_8
    · exact hpre_9
    · exact hpre_10
    · exact hpre_11
    · exact hpre_12
    · exact hpre_13
    · exact hpre_14
    · exact hpre_15
    · exact hpre_16
    · exact hpre_17
    · exact hpre_18
    · exact hpre_19
    · exact hpre_20
    · exact hpre_21
    · exact hpre_22
    · exact hpre_23

theorem hfix : ∀ i, (mulN gTM qTM (fN i) (actSWT gTM qTM iTM iiTM (XData.wordC x y) (invN gTM qTM (fN i)))).1 = 0 := by
    intro j; fin_cases j
    · exact hfix_0
    · exact hfix_1
    · exact hfix_2
    · exact hfix_3
    · exact hfix_4
    · exact hfix_5
    · exact hfix_6
    · exact hfix_7
    · exact hfix_8
    · exact hfix_9
    · exact hfix_10
    · exact hfix_11
    · exact hfix_12
    · exact hfix_13
    · exact hfix_14
    · exact hfix_15

theorem hred : ∀ j : Fin 24, (mulN gTM qTM (mulN gTM qTM (actSWT gTM qTM iTM iiTM (XData.invSW (XData.wordC x y)) (eRed j)) (2 ^ (j : ℕ), false)) (invN gTM qTM (eRed j))).1 = (XData.uprodT gTM qTM uN (aRed j)).1 := by
    intro j; fin_cases j
    · exact hred_0
    · exact hred_1
    · exact hred_2
    · exact hred_3
    · exact hred_4
    · exact hred_5
    · exact hred_6
    · exact hred_7
    · exact hred_8
    · exact hred_9
    · exact hred_10
    · exact hred_11
    · exact hred_12
    · exact hred_13
    · exact hred_14
    · exact hred_15
    · exact hred_16
    · exact hred_17
    · exact hred_18
    · exact hred_19
    · exact hred_20
    · exact hred_21
    · exact hred_22
    · exact hred_23

theorem hbv' : ∀ i, bvecT gTM qTM iTM iiTM x y fN i = bL i := by
    intro j; fin_cases j
    · exact hb_0
    · exact hb_1
    · exact hb_2
    · exact hb_3
    · exact hb_4
    · exact hb_5
    · exact hb_6
    · exact hb_7
    · exact hb_8
    · exact hb_9
    · exact hb_10
    · exact hb_11
    · exact hb_12
    · exact hb_13
    · exact hb_14
    · exact hb_15

theorem hbv : bvecT gTM qTM iTM iiTM x y fN = bL := funext hbv'

theorem hw₁ : XData.WtT gTM qTM iTM iiTM x y w₁.1 w₁.2 = XData.uprodT gTM qTM uN (bvecT gTM qTM iTM iiTM x y fN) := by
  rw [hbv]; exact hw₁'

theorem hw₂ : XData.WtT gTM qTM iTM iiTM x y w₂.1 w₂.2 =
    mulN gTM qTM (XData.uprodT gTM qTM uN (bvecT gTM qTM iTM iiTM x y fN)) (0, true) := by
  rw [hbv]; exact hw₂'

theorem covered : ∀ v ∈ xdataM0.E, xdataM0.eval (XData.wordC x y) * v ∈ commutatorSet Gmat :=
  class_covered_tab xdataM0 gTM qTM iTM iiTM (xdataM_g gH0 MActionTable_gH0) (xdataM_q gH0 MActionTable_gH0)
    (xdataM_img gH0 MActionTable_gH0) (xdataM_imgInv gH0 MActionTable_gH0) x y pre hpre fN uN hfix hdual hu2 eRed aRed hred w₁ w₂ hw₁ hw₂

end CFSG.LeanEval.Ore.M.Hmat.K018
