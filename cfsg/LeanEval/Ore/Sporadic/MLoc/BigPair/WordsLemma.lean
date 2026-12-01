module

public import CFSG.LocalAnalysis.AGLEmbedding.Norton.MON5_7.WordCheck
public import Mathlib.GroupTheory.OrderOfElement
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat

/-!
# BigPair: from kernel-checked word identities to normaliser pairs in `Gmat`

`gw (w₁ ++ w₂) = gw w₂ * gw w₁`, so the identity `wy ++ wg ~ wg ++ wy^k` reads `g * y = y^k * g`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount CFSG.Monster.Generated CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat

theorem gw_rep (w : List Native.Gen) (n : ℕ) : gw (List.replicate n w).flatten = gw w ^ n := by
  induction n with
  | zero => simp [gw_nil]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, gw_append, ih, pow_succ]

theorem eq_gw {l r a b : List Native.Gen} (h : wordLin l = wordLin r) (hl : l = a) (hr : r = b) :
    gw a = gw b := by
  subst hl hr
  exact Subtype.ext h

theorem ne_gw {l r a b : List Native.Gen} (h : wordLin l ≠ wordLin r) (hl : l = a) (hr : r = b) :
    gw a ≠ gw b := by
  subst hl hr
  exact fun e => h (congrArg Subtype.val e)

theorem ny_of_words {p k : ℕ} (hp : p.Prime) (wy wg : List Native.Gen)
    (h1 : gw (wy ++ wg) = gw (wg ++ (List.replicate k wy).flatten))
    (h2 : gw (List.replicate p wy).flatten = gw [])
    (h3 : gw wy ≠ gw []) :
    ∃ y g : Gmat, orderOf y = p ∧ g * y * g⁻¹ = y ^ k := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨gw wy, gw wg, ?_, ?_⟩
  · rw [gw_rep, gw_nil] at h2
    exact orderOf_eq_prime h2 (by rwa [gw_nil] at h3)
  · rw [mul_inv_eq_iff_eq_mul]
    rw [gw_append, gw_append, gw_rep] at h1
    exact h1

end CFSG.LeanEval.Ore.M.BigPair
