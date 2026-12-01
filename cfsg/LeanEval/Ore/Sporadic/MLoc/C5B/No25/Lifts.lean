module

public import LeanEval.Ore.Sporadic.MLoc.C5B.No25.Kd.Main
public import LeanEval.Ore.Sporadic.MLoc.C5B.No25.Words
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.CoverG
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.T5

/-!
# The two lifts `c₁ = a²`, `c₂` of generators of the Sylow `5`-subgroup `Lat5` of `Γ`

`c₁ = wordElt aG bG [0,0]`, `c₂ = wordElt aG bG w₂` (`w₂` the second generator word of `T5.Gw`).  The Monster
certificates (`No25.Kd.No25_eq`) give `c₁⁵ = c₂⁵ = 1` and `c₁ c₂ = c₂ c₁` in `Gmat`; the action on `Q/Z`
is `Lat5 1`, `Lat5 2`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
open CFSG.LeanEval.Ore.M.C5B

set_option maxRecDepth 100000

/-- the second generator word of the Sylow `5`-table -/
@[expose] def lw2 : List ℕ := [2, 2, 0, 0, 0, 2, 2, 0, 2, 2, 2, 0, 2, 0]

theorem lat5_one : T2.wm [0, 0] = T5.Lat5 1 := by decide +kernel
theorem lat5_two : T2.wm lw2 = T5.Lat5 2 := by decide +kernel

theorem lat5_indep : ∀ a < 5, ∀ b < 5, mmul (mpow (T5.Lat5 2) b) (mpow (T5.Lat5 1) a) = idM → a = 0 ∧ b = 0 := by
  decide +kernel

theorem act_word_JS (w : List ℕ) : Act DG (wordElt aG bG w) (T2.wm w) := by
  have := Act_word DG JS.a JS.b JS.MA JS.MAi JS.MB JS.MBi JS.ha JS.hb JS.hai JS.hbi w
  rw [JS_T2.hMA, JS_T2.hMAi, JS_T2.hMB, JS_T2.hMBi] at this
  exact this

open CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.C5B.No25 in
theorem lifts_data :
    (wordElt aG bG [0, 0] : HG) ^ 5 = 1 ∧ (wordElt aG bG lw2 : HG) ^ 5 = 1 ∧
      (wordElt aG bG [0, 0] : HG) * wordElt aG bG lw2 = wordElt aG bG lw2 * wordElt aG bG [0, 0] := by
  have E := Kd.No25_eq
  have e1 : ((wordElt aG bG [0, 0] : HG) : Gmat) = gw CFSG.LeanEval.Ore.M.C5B.No25.c1n := by
    rw [coe_wordElt, ← gw_catR]; exact gw_eq_of_wl E.1
  have e2 : ((wordElt aG bG lw2 : HG) : Gmat) = gw CFSG.LeanEval.Ore.M.C5B.No25.c2n := by
    rw [coe_wordElt, ← gw_catR]; exact gw_eq_of_wl E.2.1
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [Subgroup.coe_pow, e1]
    have g1 : gw CFSG.LeanEval.Ore.M.C5B.No25.c1n ^ 1 = gw CFSG.LeanEval.Ore.M.C5B.No25.c1n := pow_one _
    have g2 := pow_step (a := 1) (b := 1) g1 g1 E.2.2.1
    have g4 := pow_step (a := 2) (b := 2) g2 g2 E.2.2.2.1
    have g5 := pow_step (a := 4) (b := 1) g4 g1 E.2.2.2.2.1
    rw [show (4 + 1 : ℕ) = 5 from rfl] at g5
    rw [g5]; exact gw_nil
  · rw [Subgroup.coe_pow, e2]
    have g1 : gw CFSG.LeanEval.Ore.M.C5B.No25.c2n ^ 1 = gw CFSG.LeanEval.Ore.M.C5B.No25.c2n := pow_one _
    have g2 := pow_step (a := 1) (b := 1) g1 g1 E.2.2.2.2.2.1
    have g4 := pow_step (a := 2) (b := 2) g2 g2 E.2.2.2.2.2.2.1
    have g5 := pow_step (a := 4) (b := 1) g4 g1 E.2.2.2.2.2.2.2.1
    rw [show (4 + 1 : ℕ) = 5 from rfl] at g5
    rw [g5]; exact gw_nil
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, e1, e2]
    exact eq22 (a := CFSG.LeanEval.Ore.M.C5B.No25.c1n) (b := CFSG.LeanEval.Ore.M.C5B.No25.c2n)
      (c := CFSG.LeanEval.Ore.M.C5B.No25.c2n) (d := CFSG.LeanEval.Ore.M.C5B.No25.c1n) E.2.2.2.2.2.2.2.2

theorem exists_Lat5_lifts_pf : ∃ c₁ c₂ : HG, c₁ ∈ JS.Cs ∧ c₂ ∈ JS.Cs ∧ c₁ ^ 5 = 1 ∧ c₂ ^ 5 = 1 ∧
    c₁ * c₂ * c₁⁻¹ * c₂⁻¹ ∈ Subgroup.zpowers DG.z ∧
    ∀ a b : ℕ, a < 5 → b < 5 → c₁ ^ a * c₂ ^ b ∈ Subgroup.zpowers DG.z → a = 0 ∧ b = 0 := by
  obtain ⟨h1, h2, hc⟩ := lifts_data
  refine ⟨wordElt aG bG [0, 0], wordElt aG bG lw2, JS.wordElt_mem_Cs _, JS.wordElt_mem_Cs _, h1, h2, ?_, ?_⟩
  · rw [hc]; simp
  · intro a b ha hb hz
    have A1 : Act DG (wordElt aG bG [0, 0]) (T5.Lat5 1) := lat5_one ▸ act_word_JS _
    have A2 : Act DG (wordElt aG bG lw2) (T5.Lat5 2) := lat5_two ▸ act_word_JS _
    have A := Act_mul DG (Act_pow A1 a) (Act_pow A2 b)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hz
    obtain ⟨n, hn⟩ := DG.zpow_exists_nat k
    have hI : Act DG (1 * DG.z ^ n) idM := Act_zpow (1 : HG) idM n (Act_one DG)
    rw [one_mul, ← hn, hk] at hI
    have := Act_unique JS.hω A hI (WFM_mmul _ _) WFM_idM
    exact lat5_indep a ha b hb this

end CFSG.LeanEval.Ore.M.C5B.Gmat
