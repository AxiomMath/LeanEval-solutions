module

public import LeanEval.Ore.Sporadic.B.ExtraC3Chk0
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk1
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk2
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk3
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk4
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk5
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk6
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk7
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk8
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk9
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk10
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk11
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk12
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk13
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk14
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk15
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk16
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk17
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk18
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk19
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk20
public import LeanEval.Ore.Sporadic.B.ExtraC3Chk21
public import LeanEval.Ore.Sporadic.Local.BA.Final

/-! B piece A, Co2 2-class 3 (order 2, class size 56925): `[x, y] · E ⊆ commutatorSet B`. -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra.C3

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

/-- Each basis vector `fN i` of the affine layer is fixed by the action of the commutator word `[x,
y]` (up to the first coordinate being `0`); checked by kernel evaluation. -/
theorem hfix : ∀ i, (mulN gT qT (fN i) (actSWT gT qT iT iiT (XData.wordC x y) (invN gT qT (fN i)))).1 = 0 := by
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

/-- Reduction identities: conjugating `2 ^ j` by the reduction elements `eRed j` and acting by the
inverse word produces the unipotent product of the coefficient vector `aRed j`; checked by
kernel evaluation. -/
theorem hred : ∀ j : Fin 22, (mulN gT qT (mulN gT qT (actSWT gT qT iT iiT (XData.invSW (XData.wordC x y))
    (eRed j)) (2 ^ (j : ℕ), false)) (invN gT qT (eRed j))).1 = (XData.uprodT gT qT uN (aRed j)).1 := by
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

/-- Pointwise form of `hbv`: the `i`th coordinate of the computed basis-vector table equals the
stored table entry `bL i`. -/
theorem hbv' : ∀ i, bvecT gT qT iT iiT x y fN i = bL i := by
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

/-- The computed basis-vector table of the word `[x, y]` equals the stored table `bL`. -/
theorem hbv : bvecT gT qT iT iiT x y fN = bL := funext hbv'

/-- The first witness word `w₁` has weight equal to the unipotent product of the basis-vector table. -/
theorem hw₁ : XData.WtT gT qT iT iiT x y w₁.1 w₁.2 = XData.uprodT gT qT uN (bvecT gT qT iT iiT x y fN) := by
  rw [hbv]; exact hw₁'

/-- The second witness word `w₂` has weight equal to that of `w₁` twisted by the central involution
`(0, true)`. -/
theorem hw₂ : XData.WtT gT qT iT iiT x y w₂.1 w₂.2 =
    mulN gT qT (XData.uprodT gT qT uN (bvecT gT qT iT iiT x y fN)) (0, true) := by
  rw [hbv]; exact hw₂'

/-- Every element `v` of the enumerated carrier `E` of the class has `[x, y] * v` in the commutator
set of `B`; this is the covering step of the certificate for this class. -/
theorem covered : ∀ v ∈ xdataCarrierB.E, xdataCarrierB.eval (XData.wordC x y) * v ∈ commutatorSet (Carrier .B) :=
  class_covered_tab xdataCarrierB gT qT iT iiT xdataCarrierB_g xdataCarrierB_q xdataCarrierB_img
    xdataCarrierB_imgInv x y pre hpre fN uN hfix hdual hu2 eRed aRed hred w₁ w₂ hw₁ hw₂

end CFSG.LeanEval.Ore.Sporadic.B.Extra.C3
