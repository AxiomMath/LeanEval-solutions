module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.W29.Main
public import LeanEval.Ore.Sporadic.MLoc.BigPair.WordsLemma

/-!
# BigPair: a normaliser pair for `p = 29` in `Gmat`

`W29.w29_eq` (kernel-checked, `kd_run`) gives words `wy` (length 167) and `wg` with
`gw (wy ++ wg) = gw (wg ++ wy^12)`, `gw (wy^29) = 1`, `gw wy ≠ 1`.
Hence `y = gw wy` has order `29` and `g * y * g⁻¹ = y ^ 12`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount CFSG.Monster.Generated CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W29

theorem ny29_e0 : (pp.getD 0 ([], [])) = (l0, r0) := rfl
theorem ny29_e1 : (pp.getD 1 ([], [])) = (l1, r1) := rfl
theorem ny29_hl0 : l0 = l0.take 167 ++ l0.drop 167 := (List.take_append_drop 167 l0).symm
theorem ny29_hr0 : r0 = l0.drop 167 ++ (List.replicate 12 (l0.take 167)).flatten := rfl
theorem ny29_hl1 : l1 = (List.replicate 29 (l0.take 167)).flatten := rfl
theorem ny29_hr1 : r1 = [] := rfl
theorem ny29_hl2 : l2 = l0.take 167 := rfl
theorem ny29_hr2 : r2 = [] := rfl

theorem ny29 : ∃ y g : Gmat, orderOf y = 29 ∧ g * y * g⁻¹ = y ^ 12 := by
  obtain ⟨h0, h1, h2⟩ := w29_eq
  rw [ny29_e0] at h0
  rw [ny29_e1] at h1
  exact ny_of_words (p := 29) (k := 12) (by norm_num) (l0.take 167) (l0.drop 167)
    (eq_gw h0 ny29_hl0 ny29_hr0) (eq_gw h1 ny29_hl1 ny29_hr1)
    (ne_gw h2 ny29_hl2 ny29_hr2)

end CFSG.LeanEval.Ore.M.BigPair
