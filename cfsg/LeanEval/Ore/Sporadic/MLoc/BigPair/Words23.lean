module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.W23.Main
public import LeanEval.Ore.Sporadic.MLoc.BigPair.WordsLemma

/-!
# BigPair: a normaliser pair for `p = 23` in `Gmat`

`W23.w23_eq` (kernel-checked) gives words `wy` (length 11) and `wg` with
`gw (wy ++ wg) = gw (wg ++ wy^12)`, `gw (wy^23) = 1`, `gw (τ ++ wy) ≠ gw τ` (so `gw wy ≠ 1`).
Hence `y = gw wy` has order `23` and `g * y * g⁻¹ = y ^ 12`; `12` has order `11` mod `23`.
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
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W23

theorem ny23_e0 : (pp.getD 0 ([], [])) = (l0, r0) := rfl
theorem ny23_e1 : (pp.getD 1 ([], [])) = (l1, r1) := rfl
theorem ny23_hl0 : l0 = l0.take 11 ++ l0.drop 11 := (List.take_append_drop 11 l0).symm
theorem ny23_hr0 : r0 = l0.drop 11 ++ (List.replicate 12 (l0.take 11)).flatten := rfl
theorem ny23_hl1 : l1 = (List.replicate 23 (l0.take 11)).flatten := rfl
theorem ny23_hr1 : r1 = [] := rfl
theorem ny23_hl2 : l2 = [Native.Gen.tau] ++ l0.take 11 := rfl
theorem ny23_hr2 : r2 = [Native.Gen.tau] := rfl

theorem ny23 : ∃ y g : Gmat, orderOf y = 23 ∧ g * y * g⁻¹ = y ^ 12 := by
  obtain ⟨h0, h1, h2⟩ := w23_eq
  rw [ny23_e0] at h0
  rw [ny23_e1] at h1
  refine ny_of_words (p := 23) (k := 12) (by norm_num) (l0.take 11) (l0.drop 11)
    (eq_gw h0 ny23_hl0 ny23_hr0) (eq_gw h1 ny23_hl1 ny23_hr1) ?_
  intro h
  refine ne_gw h2 ny23_hl2 ny23_hr2 ?_
  rw [gw_append, h]
  simp [gw_nil]

theorem orderOf_twelve_23 : orderOf ((12 : ℕ) : ZMod 23) = 11 := by
  rw [orderOf_eq_iff (by norm_num)]; refine ⟨by decide, ?_⟩; decide

end CFSG.LeanEval.Ore.M.BigPair
