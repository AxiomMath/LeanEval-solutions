module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.W71.Main
public import LeanEval.Ore.Sporadic.MLoc.BigPair.WordsLemma

/-!
# BigPair: a normaliser pair for `p = 71` in `Gmat`

`W71.w71_eq` (kernel-checked, `kd_run`) gives words `wy` (length 168) and `wg` with
`gw (wy ++ wg) = gw (wg ++ wy^2)`, `gw (wy^71) = 1`, `gw wy ≠ 1`.
Hence `y = gw wy` has order `71` and `g * y * g⁻¹ = y ^ 2`.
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
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W71

theorem ny71_e0 : (pp.getD 0 ([], [])) = (l0, r0) := rfl
theorem ny71_e1 : (pp.getD 1 ([], [])) = (l1, r1) := rfl
theorem ny71_hl0 : l0 = l0.take 168 ++ l0.drop 168 := (List.take_append_drop 168 l0).symm
theorem ny71_hr0 : r0 = l0.drop 168 ++ (List.replicate 2 (l0.take 168)).flatten := rfl
theorem ny71_hl1 : l1 = (List.replicate 71 (l0.take 168)).flatten := rfl
theorem ny71_hr1 : r1 = [] := rfl
theorem ny71_hl2 : l2 = l0.take 168 := rfl
theorem ny71_hr2 : r2 = [] := rfl

theorem ny71 : ∃ y g : Gmat, orderOf y = 71 ∧ g * y * g⁻¹ = y ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := w71_eq
  rw [ny71_e0] at h0
  rw [ny71_e1] at h1
  exact ny_of_words (p := 71) (k := 2) (by norm_num) (l0.take 168) (l0.drop 168)
    (eq_gw h0 ny71_hl0 ny71_hr0) (eq_gw h1 ny71_hl1 ny71_hr1)
    (ne_gw h2 ny71_hl2 ny71_hr2)

end CFSG.LeanEval.Ore.M.BigPair
