module

public import LeanEval.Ore.Sporadic.MHmat.HH.K067Data

public section

namespace CFSG.LeanEval.Ore.M.Hmat.K067

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.M

set_option maxRecDepth 100000

theorem hred_22 : (mulN gTM qTM (mulN gTM qTM (actSWT gTM qTM iTM iiTM (XData.invSW (XData.wordC x y)) (eRed 22)) (2 ^ 22, false)) (invN gTM qTM (eRed 22))).1 = (XData.uprodT gTM qTM uN (aRed 22)).1 := by
  decide +kernel

theorem hred_23 : (mulN gTM qTM (mulN gTM qTM (actSWT gTM qTM iTM iiTM (XData.invSW (XData.wordC x y)) (eRed 23)) (2 ^ 23, false)) (invN gTM qTM (eRed 23))).1 = (XData.uprodT gTM qTM uN (aRed 23)).1 := by
  decide +kernel

end CFSG.LeanEval.Ore.M.Hmat.K067
