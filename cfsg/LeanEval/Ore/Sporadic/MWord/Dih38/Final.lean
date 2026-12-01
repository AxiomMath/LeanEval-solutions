module

public import LeanEval.Ore.Sporadic.MWord.Dih38.Main
public import LeanEval.Ore.Sporadic.MWord.Dih38.Words
public import LeanEval.Ore.Sporadic.MWord.Dih38.Ne0.Main
public import LeanEval.Ore.Sporadic.Local.DihCover
public import LeanEval.Ore.Sporadic.MWord.DihGlue

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih38

open CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443 CFSG.YGroups.Y443Native CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore
  CFSG.AGLEmbedding.Norton.MON5_7 CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Open
  CFSG.Applications.LeanEval.Ore.Sporadic.MWord

set_option maxRecDepth 100000 in
theorem hne : gw (wG ++ wG) ≠ gw [] := fun h =>
  Ne0.Ne0_eq.2 (congrArg Subtype.val h)

set_option maxRecDepth 100000 in
theorem dih_cover (h : Gmat) (hh : orderOf h = 2 * 19) (hc : IsConj (h ^ 19) tGmat) :
    h ∈ commutatorSet Gmat := by
  have E := Dih38_eq
  have g : ∀ {a b : List Native.Gen}, wordLin a = wordLin b → gw a = gw b := fun h => Subtype.ext h
  exact DihGlue.dih_cover (by norm_num : Nat.Prime 19) (by norm_num) wB wG wC wGi
    (g E.1) (g E.2.1) (g E.2.2.1) (g E.2.2.2.1) (g E.2.2.2.2.1) (g E.2.2.2.2.2)
    hne (by unfold monsterBabyOrder; norm_num) h hh hc

end CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih38
