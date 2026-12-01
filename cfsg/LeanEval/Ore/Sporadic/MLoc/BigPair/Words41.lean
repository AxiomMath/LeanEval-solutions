module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.W41.Main
public import LeanEval.Ore.Sporadic.MLoc.BigPair.WordsLemma

/-!
# BigPair: a normaliser pair for `p = 41` in `Gmat`

`W41.w41_eq` (kernel-checked, `kd_run`) gives words `wy` (length 169) and `wg` with
`gw (wy ++ wg) = gw (wg ++ wy^3)`, `gw (wy^41) = 1`, `gw wy ≠ 1`.
Hence `y = gw wy` has order `41` and `g * y * g⁻¹ = y ^ 3`.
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
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W41

theorem ny41_e0 : (pp.getD 0 ([], [])) = (l0, r0) := rfl
theorem ny41_e1 : (pp.getD 1 ([], [])) = (l1, r1) := rfl
theorem ny41_hl0 : l0 = l0.take 169 ++ l0.drop 169 := (List.take_append_drop 169 l0).symm
theorem ny41_hr0 : r0 = l0.drop 169 ++ (List.replicate 3 (l0.take 169)).flatten := rfl
theorem ny41_hl1 : l1 = (List.replicate 41 (l0.take 169)).flatten := rfl
theorem ny41_hr1 : r1 = [] := rfl
theorem ny41_hl2 : l2 = l0.take 169 := rfl
theorem ny41_hr2 : r2 = [] := rfl

theorem ny41 : ∃ y g : Gmat, orderOf y = 41 ∧ g * y * g⁻¹ = y ^ 3 := by
  obtain ⟨h0, h1, h2⟩ := w41_eq
  rw [ny41_e0] at h0
  rw [ny41_e1] at h1
  exact ny_of_words (p := 41) (k := 3) (by norm_num) (l0.take 169) (l0.drop 169)
    (eq_gw h0 ny41_hl0 ny41_hr0) (eq_gw h1 ny41_hl1 ny41_hr1)
    (ne_gw h2 ny41_hl2 ny41_hr2)

end CFSG.LeanEval.Ore.M.BigPair
