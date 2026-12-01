module

public import LeanEval.Ore.Sporadic.J4.P.P7
public import LeanEval.Ore.Sporadic.J4.Loc.Elts

/-!
# J4-P, `p = 7`: unconditional versions (the bound `|C(x7)| ≤ 840` is `J4_card_centralizer_x7_le`)
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CFSG.LeanEval.Ore.J4Loc

theorem J4_P7_unc :
    ∀ g ∈ Subgroup.centralizer ({t7} : Set J), t7 ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 7 → ¬ q ∣ orderOf g) → g ∈ commutatorSet J :=
  J4_P7 J4_card_centralizer_x7_le

theorem J4_P7_inv_unc :
    ∀ g ∈ Subgroup.centralizer ({t7⁻¹} : Set J), t7⁻¹ ∈ Subgroup.zpowers g →
      (∀ q, q.Prime → q ≠ 2 → q < 7 → ¬ q ∣ orderOf g) → g ∈ commutatorSet J :=
  J4_P7_inv J4_card_centralizer_x7_le

end CFSG.LeanEval.Ore.J4P
