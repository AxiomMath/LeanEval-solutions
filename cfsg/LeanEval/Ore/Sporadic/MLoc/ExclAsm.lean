module

public import LeanEval.Ore.Sporadic.MLoc.Excl13.X13
public import LeanEval.Ore.Sporadic.MLoc.C5B.InstanceFinal
public import LeanEval.Ore.Sporadic.MLoc.C5B.FinalGlue
public import LeanEval.Ore.Sporadic.MLoc.L5B.FiveClass
public import LeanEval.Ore.Sporadic.M3B.L3B.ExclGlue
public import LeanEval.Ore.Sporadic.M3B.L3B.H3BKlein
public import LeanEval.Ore.Sporadic.Local.SevenSMonster

/-!
# `H_Excl` assembled from the named pieces

`H_Excl_of` has exactly the statement of `Inputs.H_Excl`, modulo the following remaining hypotheses:

* `ThreeBCore` (`MLoc/Excl3B.lean`),
* `X9` (`MLoc/ExclSplit.lean`; proved as `ExclGlue.x9_excl` in `M3B/L3B/ExclGlue.lean`, modulo inputs),
* `X25` (`MLoc/ExclSplit.lean`), used through `XNot5_of`,
* `HBigPair13` (`MLoc/Excl13/X13.lean`).

Discharged here: `X2, X7, X11`, the 7B row, `X3root` (`x3root_excl h3B_holds`), `X5root`
(`h5class_holds`), `FiveBCore`, `FiveBInv` (`C5B.InstanceFinal`), `orderOf xFiveB = 5`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated (Gmat)

/-- `XNot 5` from `X25` and the proved C(5B) results. -/
theorem XNot5_of (h25 : X25) : XNot 5 :=
  X5_of L5B.h5class_holds h25 C5B.fiveBCore_holds C5B.fiveBInv_holds C5B.orderOf_xFiveB

/-- `X3root`, from the proved 3B class result. -/
theorem X3root_holds : X3root := ExclGlue.x3root_excl h3B_holds

/-- **`H_Excl`** modulo `ThreeBCore`, `X9`, `X25`, `HBigPair13`. -/
theorem H_Excl_of (hcore : ThreeBCore) (x9 : X9) (h25 : X25) (hbp : HBigPair13) :
    ∀ g : Gmat, NoInvol g → GoodRoot g ∨ orderOf g = 27 ∨ orderOf g = 29 ∨ orderOf g = 41 ∨
      orderOf g = 59 ∨ orderOf g = 71 := by
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨h1, h27, h29, h41, h59, h71⟩ := hne
  refine no_cand_of_bigpair13 hcore X3root_holds x9 (XNot5_of h25) hbp g
    ⟨hg, fun hs => ?_, h1, h27, h29, h41, h59, h71⟩
  obtain ⟨h7, hc⟩ := hs
  exact noInvol_not_sevenB g hg ⟨h7, hc⟩

end CFSG.LeanEval.Ore.M
