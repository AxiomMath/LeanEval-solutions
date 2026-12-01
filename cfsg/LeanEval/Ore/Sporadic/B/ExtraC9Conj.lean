module

public import LeanEval.Ore.Sporadic.B.ExtraTheta
public import LeanEval.Ore.Sporadic.B.ExtraC9Data

/-! B piece A, class 9: `θ [x, y]` is conjugate in `Co2` to the representative `9` of the Co2 export. -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C9

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA

/-- the index of the Co2 class -/
@[expose] def co2Index : ℕ := 9
/-- Representative word (in the Co2 generators) of the Co2 conjugacy class treated in this file. -/
@[expose] def repW : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 2, 2]
/-- Transporter word: conjugating the image of `[x, y]` by it yields the representative word `repW`. -/
@[expose] def tw : List ℕ := [1, 2, 0, 3, 0, 3, 0, 2, 0, 3, 0, 2, 2, 0, 3, 0, 2, 0, 3, 3, 1, 2, 1, 2, 2, 0, 2, 2, 0, 2, 0, 3, 0, 3, 3, 0, 2, 2, 0, 2, 2, 0, 3, 3, 1, 2, 1, 3, 1, 2, 1, 2, 2, 1, 3, 3, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 1, 3, 3, 1, 3, 1, 1, 3, 3, 1, 3, 3, 1, 3, 1, 3, 3, 3, 3, 1, 1, 2, 1, 3, 1, 3, 1, 3, 3, 3, 3, 1, 2, 2, 0, 2, 0, 3, 0, 2, 2, 0, 2, 0, 2, 0, 3, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 3, 3, 1, 3, 3, 3, 3, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 3, 3, 3, 1, 3, 3, 1, 2, 1, 2, 2, 1, 3, 1, 3]

/-- Matrix-row identity: conjugating the word `[x, y]` by the transporter word `tw` gives the
representative word `repW`, as `Co2` matrices (kernel-checked). -/
theorem conj_check : mulL (mulL (wordL tw) (rowsW (XData.wordC x y))) (wordL (invW tw)) = wordL repW := by
  decide +kernel

/-- The image under `θ` of the commutator `[x, y]` in `B` is conjugate in `Co2` to the class
representative given by the word `repW`. -/
theorem theta_conj :
    IsConj (thetaCarrierB ⟨xdataCarrierB.eval (XData.wordC x y), eval_mem_KB _⟩) (evalWordCo2 repW) := by
  rw [theta_eval]; exact conj_of_rows tw _ repW conj_check

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C9
