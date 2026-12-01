module

public import Mathlib.GroupTheory.Commutator.Basic
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.MON5_7.WordCheck
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

/-!
# Word checks for the non-real classes: `gw`-equalities and `≠ 1` by kernel evaluation
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal

open CFSG.Open CFSG.Monster.Generated

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7

theorem gw_eq_of_wl {w₁ w₂ : List Native.Gen} (h : wordLin w₁ = wordLin w₂) : gw w₁ = gw w₂ :=
  Subtype.ext h

theorem gw_ne_one_of_wl {w : List Native.Gen} (h : wordLin w ≠ wordLin []) : gw w ≠ 1 := by
  intro h1
  exact h (by rw [wordLin_nil]; exact congrArg Subtype.val h1)

theorem eq2 {a b c : List Native.Gen} (h : wordLin (b ++ a) = wordLin c) : gw a * gw b = gw c := by
  rw [← gw_append]; exact gw_eq_of_wl h

theorem eq22 {a b c d : List Native.Gen} (h : wordLin (b ++ a) = wordLin (d ++ c)) :
    gw a * gw b = gw c * gw d := by
  rw [← gw_append, ← gw_append]; exact gw_eq_of_wl h

theorem eq4 {a b c d e : List Native.Gen} (h : wordLin (d ++ c ++ b ++ a) = wordLin e) :
    gw a * gw b * gw c * gw d = gw e := by
  simp only [List.append_assoc] at h
  rw [← gw_append, ← gw_append, ← gw_append]; exact gw_eq_of_wl h

theorem gw_inv_of_wl {x xi : List Native.Gen} (h : wordLin (x ++ xi) = wordLin []) :
    gw xi = (gw x)⁻¹ := by
  have := gw_eq_of_wl h
  rw [gw_append, gw_nil] at this
  exact eq_inv_of_mul_eq_one_left this

theorem conj_of_comm {c w v : Gmat} (h : c * w = v * c) : c * w * c⁻¹ = v := by
  rw [h, mul_inv_cancel_right]

theorem pow_one_gw {g : Gmat} {w : List Native.Gen} (h : g = gw w) : g ^ 1 = gw w := by
  rw [pow_one]; exact h

theorem pow_step {g : Gmat} {a b : ℕ} {wa wb wk : List Native.Gen} (ha : g ^ a = gw wa)
    (hb : g ^ b = gw wb) (h : wordLin (wb ++ wa) = wordLin wk) : g ^ (a + b) = gw wk := by
  rw [pow_add, ha, hb]; exact eq2 h

theorem pow_reduce {g : Gmat} {n m : ℕ} (hn : g ^ n = 1) : g ^ m = g ^ (m % n) :=
  pow_eq_pow_mod m hn

end CFSG.LeanEval.Ore.M.NonReal
