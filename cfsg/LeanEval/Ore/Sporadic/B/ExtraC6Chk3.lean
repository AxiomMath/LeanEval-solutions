module

public import LeanEval.Ore.Sporadic.B.ExtraC6Data

public section

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C6

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

set_option maxRecDepth 100000

theorem hfix_4 : (mulN gT qT (fN 4) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 4)))).1 = 0 := by
  decide +kernel

theorem hfix_5 : (mulN gT qT (fN 5) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 5)))).1 = 0 := by
  decide +kernel

theorem hfix_6 : (mulN gT qT (fN 6) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 6)))).1 = 0 := by
  decide +kernel

theorem hfix_7 : (mulN gT qT (fN 7) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 7)))).1 = 0 := by
  decide +kernel

theorem hfix_8 : (mulN gT qT (fN 8) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN 8)))).1 = 0 := by
  decide +kernel

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C6
