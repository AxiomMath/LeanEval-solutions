module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.WordsLemma
public import LeanEval.Ore.Sporadic.MLoc.BigPair.PairLemmas
public import LeanEval.Ore.Sporadic.MLoc.BigPair.W17.Main

/-!
# BigPair: a normaliser pair for `p = 17` in `Gmat`

`ny17` is the one computational input for `p = 17`: an element `y` of order `17` and `g` with
`g y g⁻¹ = y³` (`3` has order `16` mod `17`, so `⟨y, g⟩ ≅ 17:16`).  It is obtained from the
normaliser `17:16` of a Sylow `17`-subgroup in `Fi23 ⊂ Fi24'` (lifted to `3.Fi24' ⊂ M`):
`W17.w17_eq` (kernel-checked, `kd_run`) gives words `wy` (`28` Y442-letters) and `wg` (`132` letters) with
`gw (wy ++ wg) = gw (wg ++ wy^3)`, `gw (wy^17) = 1`, `gw wy ≠ 1`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount CFSG.Monster.Generated CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat
  CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.BigPair.W17

theorem orderOf_three_17 : orderOf ((3 : ℕ) : ZMod 17) = 16 := by
  rw [orderOf_eq_iff (by norm_num)]; refine ⟨by decide, ?_⟩; decide

theorem ny17_e0 : (pp.getD 0 ([], [])) = (l0, r0) := rfl
theorem ny17_e1 : (pp.getD 1 ([], [])) = (l1, r1) := rfl

/-- `N_M(17A) ⊇ 17:16`: `y` of order `17` in `Gmat` and `g` with `g y g⁻¹ = y³`, certified by
kernel-checked words (`W17`). -/
theorem ny17 : ∃ y g : Gmat, orderOf y = 17 ∧ g * y * g⁻¹ = y ^ 3 := by
  obtain ⟨h0, h1, h2⟩ := w17_eq
  rw [ny17_e0] at h0
  rw [ny17_e1] at h1
  exact ny_of_words (p := 17) (k := 3) (by norm_num) wy wg
    (eq_gw h0 rfl rfl) (eq_gw h1 rfl rfl) (ne_gw h2 rfl rfl)

/-- `HasNormWordDvd Gmat 17 16`, from `ny17`. -/
theorem hasNormWordDvd_Gmat_17 : HasNormWordDvd Gmat 17 16 :=
  (hasNormWord_of ny17 orderOf_three_17).toDvd (by norm_num)

end CFSG.LeanEval.Ore.M.BigPair
