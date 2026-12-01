module

public import LeanEval.Ore.Sporadic.M3B.OrderA.UbMain
public import LeanEval.Ore.Sporadic.M3B.OrderA.Chain

/-!
# M-3B P9: the order of `ρ(H0)`
-/

public section

namespace CFSG.LeanEval.Ore.M3B

/-- the upper bound of P9: `|ρ(H0)| ≤ 2 * |Suz|` (full verified BSGS) -/
theorem card_rhoH0_range_le : Nat.card rhoH0.range ≤ 2 * 448345497600 := by
  have h := card_closure_Y0_le
  have e : Subgroup.closure (Yf 0) = rhoH0.range := by
    rw [← Kof_g0, ← Yf_eq 0 (by norm_num)]
    simp [gf, mf]
  rw [e] at h
  omega

/-- P9: `|ρ(H0)| = 2 * |Suz|` -/
theorem card_rhoH0_range : Nat.card rhoH0.range = 2 * 448345497600 :=
  le_antisymm card_rhoH0_range_le two_mul_suz_le_card_rhoH0_range

end CFSG.LeanEval.Ore.M3B
