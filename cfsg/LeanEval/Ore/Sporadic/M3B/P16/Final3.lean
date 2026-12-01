module

public import LeanEval.Ore.Sporadic.M3B.P16.Final2
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Main

/-!
# M3B P16: `h5` with all R-level leaves discharged

`p16_h5_closed`: `5 ∣ [C(tbw) : H0] - 1` from `Bridge`, `h2A` and `ker ρ = Q` only
(`H1 = hcls5`, `H2 = H3_aR`, `H600 = H600_aR` from 1ecb2b24's `P16S`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned CFSG.Open CFSG.Monster.Existence

theorem p16_h5_closed (hB : Bridge)
    (h2A : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) = 2 * monsterBabyOrder)
    (hker : rhoH0.ker = QQ.subgroupOf H0) :
    5 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1 :=
  p16_h5' hB h2A hker (hcls5 (aR hB) (coe_aR hB)) (H3_aR (aR hB) (coe_aR hB))
    (H600_aR (aR hB) (coe_aR hB))

end CFSG.LeanEval.Ore.M3B
