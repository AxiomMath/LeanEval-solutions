module

public import LeanEval.Ore.Sporadic.MHmat.HH.K032Data

public section

namespace CFSG.LeanEval.Ore.M.Hmat.K032

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.M

set_option maxRecDepth 100000

theorem hw₁' : XData.WtT gTM qTM iTM iiTM x y w₁.1 w₁.2 = XData.uprodT gTM qTM uN bL := by
  decide +kernel

theorem hw₂' : XData.WtT gTM qTM iTM iiTM x y w₂.1 w₂.2 = mulN gTM qTM (XData.uprodT gTM qTM uN bL) (0, true) := by
  decide +kernel

end CFSG.LeanEval.Ore.M.Hmat.K032
