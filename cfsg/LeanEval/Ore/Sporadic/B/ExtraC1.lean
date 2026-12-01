module

public import LeanEval.Ore.Sporadic.B.ExtraC1Chk0
public import LeanEval.Ore.Sporadic.B.ExtraC1Chk1
public import LeanEval.Ore.Sporadic.B.ExtraC1Chk2
public import LeanEval.Ore.Sporadic.B.ExtraC1Chk3
public import LeanEval.Ore.Sporadic.B.ExtraC1Chk4
public import LeanEval.Ore.Sporadic.B.ExtraC1Chk5
public import LeanEval.Ore.Sporadic.B.ExtraTheta

/-! B piece A: the coset `E` itself is in `commutatorSet B`. -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C1

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA CFSG.Blueprint CFSG.Blueprint.NativeSporadic

/-- The precomputed table `pre j` of weights realises the power `2 ^ j` in the first coordinate of
the weight map, for every `j < 22` (checked by kernel evaluation, chunked in the `Chk` files). -/
theorem hpre : ∀ j : Fin 22, (XData.WtT gT qT iT iiT x y (pre j).1 (pre j).2).1 = 2 ^ (j : ℕ) := by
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

/-- The matrix rows of the commutator word `[x, y]` form the identity matrix (kernel-checked). -/
theorem rows_one : rowsW (XData.wordC x y) = idL := by decide +kernel

/-- Every element `v` of the enumerated carrier `E` of the class lies in the commutator set of `B`;
this is the covering step of the certificate for this class. -/
theorem covered : ∀ v ∈ xdataCarrierB.E, v ∈ commutatorSet (Carrier .B) :=
  id_covered_tab xdataCarrierB gT qT iT iiT xdataCarrierB_g xdataCarrierB_q xdataCarrierB_img
    xdataCarrierB_imgInv x y pre hpre (eval_mem_E_of_rows _ rows_one) 0 4 hgij uN hdual aRed hred

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C1
