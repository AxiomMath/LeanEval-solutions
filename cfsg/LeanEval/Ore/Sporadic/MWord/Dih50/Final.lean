module

public import LeanEval.Ore.Sporadic.MWord.Dih50.Main
public import LeanEval.Ore.Sporadic.MWord.Dih50.Words
public import LeanEval.Ore.Sporadic.Local.DihCover
public import LeanEval.Ore.Sporadic.MWord.DihGlue

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih50

open CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443 CFSG.YGroups.Y443Native CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore
  CFSG.AGLEmbedding.Norton.MON5_7 CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Open
  CFSG.Applications.LeanEval.Ore.Sporadic.MWord

/-- The Dih50 element `g = gw wG` (order 50, `g ^ 25 = tGmat`). -/
@[expose] noncomputable def g50 : Gmat := gw wG

set_option maxRecDepth 100000 in
theorem dih50_cover
    (hcov : ∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 25 →
      ∃ x ∈ Subgroup.centralizer ({tGmat} : Set Gmat), x * y * x⁻¹ = g50 ^ 26)
    (h : Gmat) (hh : orderOf h = 50) (hc : IsConj (h ^ 25) tGmat) : h ∈ commutatorSet Gmat := by
  have E := Dih50_eq
  have g : ∀ {a b : List Native.Gen}, wordLin a = wordLin b → gw a = gw b := fun h => Subtype.ext h
  exact DihGlue.dih_single_cover (q := 25) (by norm_num) wB wG wC wGi
    (g E.1) (g E.2.1) (g E.2.2.1) (g E.2.2.2.1) (g E.2.2.2.2.1) (g E.2.2.2.2.2) hcov h hh hc

end CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih50
