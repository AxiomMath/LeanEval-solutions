module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.W59.Main
public import LeanEval.Ore.Sporadic.MLoc.BigPair.WordsLemma

/-!
# BigPair: a normaliser pair for `p = 59` in `Gmat`

`W59.w59_eq` (kernel-checked, `kd_run`) gives words `wy` (length 138) and `wg` with
`gw (wy ++ wg) = gw (wg ++ wy^3)`, `gw (wy^59) = 1`, `gw wy ≠ 1`.
Hence `y = gw wy` has order `59` and `g * y * g⁻¹ = y ^ 3`.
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
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W59

theorem ny59_e0 : (pp.getD 0 ([], [])) = (l0, r0) := rfl
theorem ny59_e1 : (pp.getD 1 ([], [])) = (l1, r1) := rfl
theorem ny59_hl0 : l0 = l0.take 138 ++ l0.drop 138 := (List.take_append_drop 138 l0).symm
theorem ny59_hr0 : r0 = l0.drop 138 ++ (List.replicate 3 (l0.take 138)).flatten := rfl
theorem ny59_hl1 : l1 = (List.replicate 59 (l0.take 138)).flatten := rfl
theorem ny59_hr1 : r1 = [] := rfl
theorem ny59_hl2 : l2 = l0.take 138 := rfl
theorem ny59_hr2 : r2 = [] := rfl

theorem ny59 : ∃ y g : Gmat, orderOf y = 59 ∧ g * y * g⁻¹ = y ^ 3 := by
  obtain ⟨h0, h1, h2⟩ := w59_eq
  rw [ny59_e0] at h0
  rw [ny59_e1] at h1
  exact ny_of_words (p := 59) (k := 3) (by norm_num) (l0.take 138) (l0.drop 138)
    (eq_gw h0 ny59_hl0 ny59_hr0) (eq_gw h1 ny59_hl1 ny59_hr1)
    (ne_gw h2 ny59_hl2 ny59_hr2)

end CFSG.LeanEval.Ore.M.BigPair
