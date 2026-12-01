module

public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMFiveNoCompK

/-!
# `L5B`: rationality of the class of `xFiveB`

Shows the Monster element `xFiveB` of order 5 is conjugate to `xFiveB ^ k` for every `k` prime to 5, using explicit normaliser images (`fiveNImg`, `fiveNW`) checked by computation in `Gmat`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 8000

namespace CFSG.LeanEval.Ore.M.L5B

open CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFive
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveCensus
  _root_.Timmesfeld.PcFive _root_.Timmesfeld.PcReg CFSG.Blueprint CFSG.Monster.Generated
  CFSG.AGLEmbedding.Norton.MON5_7

/-- The ascending product with only the last exponent `k` is `xFiveB ^ k`. -/
theorem prodAsc_last (k : ℕ) (a : Array ℕ) (hk : a = #[0, 0, 0, 0, 0, 0, 0, 0, k]) :
    prodAsc fiveGenG a = xFiveB ^ k := by
  rw [hk]
  simp [prodAsc, List.range_succ, xFiveB]

/-- Each of the three normaliser image words is conjugate to `xFiveB` via the explicit element `gw fiveNW[j]`. -/
theorem norm_last (j : ℕ) (hj : j < 3) :
    ∃ c : Gmat, c * xFiveB * c⁻¹ = prodAsc fiveGenG ((fiveNImg[j]!)[8]!) := by
  refine ⟨gw fiveNW[j]!, ?_⟩
  rw [← lift_wordF_eq]
  exact fiveNorm_holds j hj 8 (by norm_num)

/-- `xFiveB` is conjugate to its square. -/
theorem xFiveB_conj_two : ∃ c : Gmat, c * xFiveB * c⁻¹ = xFiveB ^ 2 := by
  obtain ⟨c, hc⟩ := norm_last 1 (by norm_num)
  refine ⟨c, ?_⟩
  rw [hc]
  exact prodAsc_last 2 _ (by decide +kernel)

/-- `xFiveB` is conjugate to its cube. -/
theorem xFiveB_conj_three : ∃ c : Gmat, c * xFiveB * c⁻¹ = xFiveB ^ 3 := by
  obtain ⟨c, hc⟩ := norm_last 2 (by norm_num)
  refine ⟨c, ?_⟩
  rw [hc]
  exact prodAsc_last 3 _ (by decide +kernel)

/-- `xFiveB ^ 5 = 1`. -/
theorem xFiveB_pow_five : xFiveB ^ 5 = 1 := by
  obtain ⟨P, -, ho, -⟩ := sylowData_xFiveB
  rw [← ho]; exact pow_orderOf_eq_one _

/-- `xFiveB` is conjugate to every power coprime to 5 (the class is rational). -/
theorem xFiveB_conj_pow {k : ℕ} (hk : ¬ 5 ∣ k) : IsConj xFiveB (xFiveB ^ k) := by
  have h5 := xFiveB_pow_five
  have hmod : xFiveB ^ k = xFiveB ^ (k % 5) := by
    conv_lhs => rw [← Nat.div_add_mod k 5, pow_add, pow_mul, h5, one_pow, one_mul]
  rw [hmod]
  have hr : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  rcases hr with h | h | h | h <;> rw [h]
  · rw [pow_one]
  · obtain ⟨c, hc⟩ := xFiveB_conj_two
    exact isConj_iff.2 ⟨c, hc⟩
  · obtain ⟨c, hc⟩ := xFiveB_conj_three
    exact isConj_iff.2 ⟨c, hc⟩
  · obtain ⟨c, hc⟩ := xFiveB_conj_two
    refine isConj_iff.2 ⟨c * c, ?_⟩
    calc c * c * xFiveB * (c * c)⁻¹ = c * (c * xFiveB * c⁻¹) * c⁻¹ := by group
      _ = c * xFiveB ^ 2 * c⁻¹ := by rw [hc]
      _ = (c * xFiveB * c⁻¹) ^ 2 := by rw [conj_pow]
      _ = (xFiveB ^ 2) ^ 2 := by rw [hc]
      _ = xFiveB ^ 4 := by rw [← pow_mul]

end CFSG.LeanEval.Ore.M.L5B
