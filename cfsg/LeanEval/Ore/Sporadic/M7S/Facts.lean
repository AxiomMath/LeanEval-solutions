module

public import LeanEval.Ore.Sporadic.M7S.Data.Main
public import LeanEval.Ore.Sporadic.M7S.DataNe.Main
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus

/-!
# 7S-5: a 2B-type involution and two non-commuting 7-elements centralising `gq 5`

`wG`, `y1G`, `y2G : Gmat` (words from `tools/s75_data.py`, kernel-checked in `M7S/Data`,
`M7S/DataNe`):
* `orderOf wG = 2`, `wG * gq 5 = gq 5 * wG`;
* `orderOf yiG = 7`, `yiG * gq 5 = gq 5 * yiG`, `yiG * wG = wG * yiG`;
* `y1G * y2G ≠ y2G * y1G`.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M7S

open CFSG.Monster.Generated CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus
open CFSG.Applications.LeanEval.Ore.Sporadic.M7S.Data

/-- the involution -/
@[expose] noncomputable def wG : Gmat := gw wW
/-- first 7-element -/
@[expose] noncomputable def y1G : Gmat := gw y1W
/-- second 7-element -/
@[expose] noncomputable def y2G : Gmat := gw y2W

private theorem E (i : ℕ) (hi : i < 8) :
    gw (pp.getD i ([], [])).1 = gw (pp.getD i ([], [])).2 := by
  apply Subtype.ext
  have h := s75_eq
  interval_cases i
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2]

private theorem N (i : ℕ) (hi : i < 2) :
    gw (CFSG.Applications.LeanEval.Ore.Sporadic.M7S.DataNe.pp.getD i ([], [])).1 ≠
      gw (CFSG.Applications.LeanEval.Ore.Sporadic.M7S.DataNe.pp.getD i ([], [])).2 := by
  intro e
  have h := CFSG.Applications.LeanEval.Ore.Sporadic.M7S.DataNe.s75ne_ne
  interval_cases i
  exacts [h.1 (congrArg Subtype.val e), h.2 (congrArg Subtype.val e)]

private theorem gq5 : gq 5 = gw CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenData.wq5 := rfl

theorem wG_ne_one : wG ≠ 1 := by
  have h := N 0 (by decide)
  change gw wW ≠ gw [] at h
  rwa [gw_nil] at h

theorem wG_sq : wG ^ 2 = 1 := by
  have h := E 0 (by decide)
  change gw (wW ++ wW) = gw [] at h
  rw [gw_append, gw_nil] at h; rw [pow_two]; exact h

theorem orderOf_wG : orderOf wG = 2 := orderOf_eq_prime wG_sq wG_ne_one

theorem wG_comm : wG * gq 5 = gq 5 * wG := by
  have h := E 1 (by decide)
  change gw (wW ++ _) = gw (_ ++ wW) at h
  rw [gw_append, gw_append] at h; rw [gq5]; exact h.symm

private theorem pow7 (w : List Native.Gen) (h : gw (w ++ w ++ w ++ w ++ w ++ w ++ w) = gw []) :
    gw w ^ 7 = 1 := by
  simp only [gw_append, gw_nil] at h
  rw [← h]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem y1G_pow : y1G ^ 7 = 1 := pow7 _ (E 2 (by decide))
theorem y2G_pow : y2G ^ 7 = 1 := pow7 _ (E 3 (by decide))

theorem y1G_comm_z : y1G * gq 5 = gq 5 * y1G := by
  have h := E 4 (by decide)
  change gw (y1W ++ _) = gw (_ ++ y1W) at h
  rw [gw_append, gw_append] at h; rw [gq5]; exact h.symm

theorem y2G_comm_z : y2G * gq 5 = gq 5 * y2G := by
  have h := E 5 (by decide)
  change gw (y2W ++ _) = gw (_ ++ y2W) at h
  rw [gw_append, gw_append] at h; rw [gq5]; exact h.symm

theorem y1G_comm_w : y1G * wG = wG * y1G := by
  have h := E 6 (by decide)
  change gw (y1W ++ wW) = gw (wW ++ y1W) at h
  rw [gw_append, gw_append] at h; exact h.symm

theorem y2G_comm_w : y2G * wG = wG * y2G := by
  have h := E 7 (by decide)
  change gw (y2W ++ wW) = gw (wW ++ y2W) at h
  rw [gw_append, gw_append] at h; exact h.symm

theorem y_noncomm : y1G * y2G ≠ y2G * y1G := by
  have h := N 1 (by decide)
  change gw (y1W ++ y2W) ≠ gw (y2W ++ y1W) at h
  rw [gw_append, gw_append] at h; exact fun e => h e.symm

theorem y1G_ne_one : y1G ≠ 1 := by
  rintro e; exact y_noncomm (by rw [e, one_mul, mul_one])

theorem y2G_ne_one : y2G ≠ 1 := by
  rintro e; exact y_noncomm (by rw [e, one_mul, mul_one])

theorem orderOf_y1G : orderOf y1G = 7 :=
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  orderOf_eq_prime y1G_pow y1G_ne_one
theorem orderOf_y2G : orderOf y2G = 7 :=
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  orderOf_eq_prime y2G_pow y2G_ne_one

/-- 7S-5 bundle -/
theorem s75 :
    orderOf wG = 2 ∧ wG * gq 5 = gq 5 * wG ∧
    orderOf y1G = 7 ∧ orderOf y2G = 7 ∧
    y1G * gq 5 = gq 5 * y1G ∧ y2G * gq 5 = gq 5 * y2G ∧
    y1G * wG = wG * y1G ∧ y2G * wG = wG * y2G ∧ y1G * y2G ≠ y2G * y1G :=
  ⟨orderOf_wG, wG_comm, orderOf_y1G, orderOf_y2G, y1G_comm_z, y2G_comm_z, y1G_comm_w,
    y2G_comm_w, y_noncomm⟩

end CFSG.LeanEval.Ore.M7S

