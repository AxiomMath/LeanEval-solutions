module

public import LeanEval.Ore.Sporadic.Local.ThreeBTemplate
public import LeanEval.Ore.Sporadic.MLoc.Defs
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBData

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated (Gmat)
open CFSG.AGLEmbedding.Norton.MON5_7 (tbw)
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- The `3B` core input (the agreed `H3B_core` form): `O₃(C(tbw))` is a subgroup `QQ` of `Gmat`
that contains its own centraliser in `C(tbw)`. -/
@[expose] def ThreeBCore : Prop :=
  (CFSG.pCore 3 (Subgroup.centralizer ({tbw} : Set Gmat))).map
      (Subgroup.centralizer ({tbw} : Set Gmat)).subtype = ThreeBNF.QQ ∧
    ∀ g ∈ Subgroup.centralizer ({tbw} : Set Gmat),
      (∀ r ∈ ThreeBNF.QQ, g * r = r * g) → g ∈ ThreeBNF.QQ

/-- The inverting involution input: an involution `w` commuting with `tbw` that inverts
`O₃(C(tbw)) ⧸ ⟨tbw⟩`. -/
@[expose] def ThreeBInv : Prop :=
  ∃ w : Gmat, orderOf w = 2 ∧ w * tbw = tbw * w ∧
    ∀ r ∈ CFSG.pCore 3 (Subgroup.centralizer ({tbw} : Set Gmat)),
      w * (r : Gmat) * w⁻¹ * (r : Gmat) ∈ Subgroup.zpowers tbw

/-- An element with `3 ∥ o(g)` and a `3B` power commutes with an involution, given the two
`3B` inputs. -/
theorem commute_involution_of_threeB (hcore : ThreeBCore) (hinv : ThreeBInv)
    (g : Gmat) (h3 : 3 ∣ orderOf g) (h9 : ¬ 9 ∣ orderOf g)
    (hg : IsConj (g ^ (orderOf g / 3)) tbw) :
    ∃ w : Gmat, orderOf w = 2 ∧ w * g = g * w := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨h1, h2⟩ := hcore
  obtain ⟨w, hw, hwz, hwinv⟩ := hinv
  exact exists_involution_commute_of_threeB_core tbw w
    CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF.orderOf_tbw hw hwz ThreeBNF.QQ h1 h2 hwinv g h3 h9 hg

end CFSG.LeanEval.Ore.M
