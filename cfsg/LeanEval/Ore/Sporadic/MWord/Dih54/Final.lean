module

public import LeanEval.Ore.Sporadic.MWord.Dih54.Main
public import LeanEval.Ore.Sporadic.MWord.Dih54.Words
public import LeanEval.Ore.Sporadic.Local.DihCover
public import LeanEval.Ore.Sporadic.MWord.DihGlue

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih54

open CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443 CFSG.YGroups.Y443Native CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore
  CFSG.AGLEmbedding.Norton.MON5_7 CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Open
  CFSG.Applications.LeanEval.Ore.Sporadic.MWord

/-- The Dih54 element `g = gw wG` (order 54, `g ^ 27 = tGmat`). -/
@[expose] noncomputable def g54 : Gmat := gw wG

set_option maxRecDepth 100000 in
theorem dih54_cover
    (hcov : ∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 27 →
      ∃ x ∈ Subgroup.centralizer ({tGmat} : Set Gmat), x * y * x⁻¹ = g54 ^ 28)
    (h : Gmat) (hh : orderOf h = 54) (hc : IsConj (h ^ 27) tGmat) : h ∈ commutatorSet Gmat := by
  have E := Dih54_eq
  have g : ∀ {a b : List Native.Gen}, wordLin a = wordLin b → gw a = gw b := fun h => Subtype.ext h
  exact DihGlue.dih_single_cover (q := 27) (by norm_num) wB wG wC wGi
    (g E.1) (g E.2.1) (g E.2.2.1) (g E.2.2.2.1) (g E.2.2.2.2.1) (g E.2.2.2.2.2) hcov h hh hc

end CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih54
