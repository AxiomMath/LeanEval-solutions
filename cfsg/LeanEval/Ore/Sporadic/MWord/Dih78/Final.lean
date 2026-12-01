module

public import LeanEval.Ore.Sporadic.MWord.Dih78.Main
public import LeanEval.Ore.Sporadic.MWord.Dih78.Words
public import LeanEval.Ore.Sporadic.Local.DihCover
public import LeanEval.Ore.Sporadic.MWord.DihGlue

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih78

open CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443 CFSG.YGroups.Y443Native CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore
  CFSG.AGLEmbedding.Norton.MON5_7 CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Open
  CFSG.Applications.LeanEval.Ore.Sporadic.MWord

/-- The Dih78 element `g = gw wG` (order 78, `g ^ 39 = tGmat`). -/
@[expose] noncomputable def g78 : Gmat := gw wG

set_option maxRecDepth 100000 in
theorem dih78_cover
    (hcov : ∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 39 →
      ∃ x ∈ Subgroup.centralizer ({tGmat} : Set Gmat), x * y * x⁻¹ = g78 ^ 40)
    (h : Gmat) (hh : orderOf h = 78) (hc : IsConj (h ^ 39) tGmat) : h ∈ commutatorSet Gmat := by
  have E := Dih78_eq
  have g : ∀ {a b : List Native.Gen}, wordLin a = wordLin b → gw a = gw b := fun h => Subtype.ext h
  exact DihGlue.dih_single_cover (q := 39) (by norm_num) wB wG wC wGi
    (g E.1) (g E.2.1) (g E.2.2.1) (g E.2.2.2.1) (g E.2.2.2.2.1) (g E.2.2.2.2.2) hcov h hh hc

end CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih78
