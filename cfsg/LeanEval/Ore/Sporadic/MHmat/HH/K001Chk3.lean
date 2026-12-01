module

public import LeanEval.Ore.Sporadic.MHmat.HH.K001Data

public section

namespace CFSG.LeanEval.Ore.M.Hmat.K001

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.M

set_option maxRecDepth 100000

theorem hred_20 : (mulN gTM qTM (mulN gTM qTM (actSWT gTM qTM iTM iiTM (XData.invSW (XData.wordC x y)) (eRed 20)) (2 ^ 20, false)) (invN gTM qTM (eRed 20))).1 = (XData.uprodT gTM qTM uN (aRed 20)).1 := by
  decide +kernel

theorem hred_21 : (mulN gTM qTM (mulN gTM qTM (actSWT gTM qTM iTM iiTM (XData.invSW (XData.wordC x y)) (eRed 21)) (2 ^ 21, false)) (invN gTM qTM (eRed 21))).1 = (XData.uprodT gTM qTM uN (aRed 21)).1 := by
  decide +kernel

theorem hred_22 : (mulN gTM qTM (mulN gTM qTM (actSWT gTM qTM iTM iiTM (XData.invSW (XData.wordC x y)) (eRed 22)) (2 ^ 22, false)) (invN gTM qTM (eRed 22))).1 = (XData.uprodT gTM qTM uN (aRed 22)).1 := by
  decide +kernel

theorem hred_23 : (mulN gTM qTM (mulN gTM qTM (actSWT gTM qTM iTM iiTM (XData.invSW (XData.wordC x y)) (eRed 23)) (2 ^ 23, false)) (invN gTM qTM (eRed 23))).1 = (XData.uprodT gTM qTM uN (aRed 23)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.M.Hmat.K001
