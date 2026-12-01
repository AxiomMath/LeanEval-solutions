module

public import LeanEval.Ore.Sporadic.M3B.L3B.H3B
public import LeanEval.Ore.Sporadic.M3B.H3BData.Main

/-!
# 3B uniqueness: the KleinData claim, and `h3B_holds`

The three elements `tG 3 * tbw ^ e` (corpus KleinData claim `(3, 0, 2)`):
* `e = 0` (3A): inverted by the 2A involution `gw aW`, conjugate to `gw tstdW` by `gw hW`;
* `e = 1, 2` (3B): conjugate to `tbw` by `gw c1W`, `gw c2W`.
Kernel identities in `M3B/H3BData` (`h3b_eq`, data from mmgroup, `tools/h3b/`).
-/

public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.H3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.Open CFSG.Monster.AxisCount CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated
  CFSG.Monster.Existence
open CFSG.Applications.LeanEval.Ore.Sporadic.M3B.H3BData

/-- The `i`-th kernel-checked word identity of the Klein data (`i < 5`). -/
private theorem E (i : ℕ) (hi : i < 5) :
    gw (pp.getD i ([], [])).1 = gw (pp.getD i ([], [])).2 := by
  apply Subtype.ext
  have h := h3b_eq
  interval_cases i
  exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

/-- The word `tkW3` evaluates to the corpus element `tG 3`. -/
private theorem tG3_eq : gw tkW3 = tG 3 := by
  have hE := m3bEqs_all
  have hE' : agreeAll (m3bBaseEqs ++ m3bClassEqs) = true := hE
  obtain ⟨-, -, htk, -, -⟩ := base_facts (agreeAll_append_iff.1 hE').1
  have h := htk 3 (by norm_num) le_rfl
  rwa [tkW_three] at h

/-- The word `tstdW` evaluates to a 2A involution. -/
private theorem tstd_twoA : IsTwoA (gw tstdW) := by
  have hE := m3bEqs_all
  have hE' : agreeAll (m3bBaseEqs ++ m3bClassEqs) = true := hE
  obtain ⟨-, -, -, -, hstd⟩ := base_facts (agreeAll_append_iff.1 hE').1
  have ht : IsTwoA tGmat := ⟨CFSG.Monster.Tri.orderOf_tGmat, natCard_centralizer_tStar⟩
  exact ht.of_isConj hstd

/-- `tG 3` (class 3A) is inverted by a 2A involution. -/
theorem klein_e0 : InvertedByTwoA (tG 3) := by
  have e1 := E 0 (by decide)
  have e2 := E 1 (by decide)
  have e3 := E 2 (by decide)
  change gw (aW ++ aW) = gw [] at e1
  change gw (aW ++ tkW3 ++ aW ++ tkW3) = gw [] at e2
  change gw (tstdW ++ hW) = gw (hW ++ aW) at e3
  simp only [gw_append, gw_nil] at e1 e2 e3
  have hα := tstd_twoA.of_isConj (isConj_of_mul_eq e3)
  rw [← tG3_eq]
  exact ⟨gw aW, hα.1, hα.2, conj_inv_of_sq e1 (by simpa [mul_assoc] using e2)⟩

/-- `r c = c tbw` shows `r` is conjugate to `tbw`. -/
private theorem conj_of {c r : Gmat} (h : r * c = c * tbw) : IsConj tbw r :=
  isConj_iff.2 ⟨c, by rw [← h]; group⟩

/-- `tG 3 * tbw` is conjugate to `tbw` (class 3B). -/
theorem klein_e1 : IsConj tbw (tG 3 * tbw) := by
  have e := E 3 (by decide)
  change gw (c1W ++ (tbW ++ tkW3)) = gw (tbW ++ c1W) at e
  simp only [gw_append] at e
  have hw : gw tbW = tbw := rfl
  rw [hw, tG3_eq] at e
  exact conj_of e

/-- `tG 3 * tbw ^ 2` is conjugate to `tbw` (class 3B). -/
theorem klein_e2 : IsConj tbw (tG 3 * tbw ^ 2) := by
  have e := E 4 (by decide)
  change gw (c2W ++ (tbW ++ tbW ++ tkW3)) = gw (tbW ++ c2W) at e
  simp only [gw_append] at e
  have hw : gw tbW = tbw := rfl
  rw [hw, tG3_eq] at e
  rw [← pow_two] at e
  exact conj_of e

/-- The KleinData claim: `tG 3 * tbw ^ e` is `Good3B` for `e < 3`. -/
theorem klein_good : ∀ e < 3, Good3B (tG 3 * tbw ^ e) := by
  intro e he
  interval_cases e
  · rw [pow_zero, mul_one]; exact Or.inl klein_e0
  · rw [pow_one]; exact Or.inr klein_e1
  · exact Or.inr klein_e2

end CFSG.LeanEval.Ore.M.H3B

namespace CFSG.LeanEval.Ore.M

/-- **3B uniqueness**: an element of order 3 not inverted by a 2A involution is conjugate to `tbw`
(the hypothesis of `x3root_of`). -/
theorem h3B_holds : ∀ y : CFSG.Monster.Generated.Gmat, orderOf y = 3 →
    ¬ CFSG.HardMathSupport.Timmesfeld.SporadicBalance.InvertedByTwoA y →
    IsConj CFSG.AGLEmbedding.Norton.MON5_7.tbw y :=
  H3B.h3B_of_klein H3B.klein_good

end CFSG.LeanEval.Ore.M

end
