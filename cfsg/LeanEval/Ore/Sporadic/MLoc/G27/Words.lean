module

public import LeanEval.Ore.Sporadic.MLoc.G27.Core
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBWit

/-!
# H_27b: the Native words of `h` and `β`, and the two Monster identities as hypotheses of the next file
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.G27

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated CFSG.Monster.AxisCount
  CFSG.YGroups.Y443 CFSG.YGroups.Y443Native

/-- Native word of `wordG l` (`gw (l₁ ++ l₂) = gw l₂ * gw l₁`) -/
@[expose] def wordW (l : List ℕ) : List Native.Gen := l.reverse.flatMap letterW

theorem wordW_cons (a : ℕ) (l : List ℕ) : wordW (a :: l) = wordW l ++ letterW a := by
  simp [wordW, List.flatMap_append]

theorem gw_wordW (h1 : gw b1iW = tbb₁⁻¹) (h2 : gw b2iW = tbb₂⁻¹) :
    ∀ l : List ℕ, gw (wordW l) = wordG l
  | [] => by simp [wordW, wordG, gw_nil]
  | a :: l => by
    rw [wordW_cons, gw_append, gw_letterW h1 h2, gw_wordW h1 h2 l, wordG]

/-- first Monster identity: `h⁹ = tbw²` -/
@[expose] def idPow : List Native.Gen × List Native.Gen := (powL 9 (wordW hList), powL 2 tbW)

/-- second Monster identity: `h β h = β nf c0` -/
@[expose] def idRel : List Native.Gen × List Native.Gen :=
  (wordW hList ++ wordW bList ++ wordW hList, nfW c0List 1 ++ wordW bList)

theorem hpow_of (h1 : gw b1iW = tbb₁⁻¹) (h2 : gw b2iW = tbb₂⁻¹)
    (h : gw idPow.1 = gw idPow.2) : hG ^ 9 = tbw ^ 2 := by
  have e1 : gw idPow.1 = hG ^ 9 := by
    show gw (powL 9 (wordW hList)) = _
    rw [tb_gw_powL, gw_wordW h1 h2]; rfl
  have e2 : gw idPow.2 = tbw ^ 2 := by
    show gw (powL 2 tbW) = _
    rw [tb_gw_powL]; rfl
  rw [← e1, ← e2]; exact h

theorem hrel_of (h1 : gw b1iW = tbb₁⁻¹) (h2 : gw b2iW = tbb₂⁻¹)
    (h : gw idRel.1 = gw idRel.2) : hG * bG * hG = bG * tbSys.nf c0E := by
  have e1 : gw idRel.1 = hG * bG * hG := by
    show gw (wordW hList ++ wordW bList ++ wordW hList) = _
    rw [gw_append, gw_append, gw_wordW h1 h2, gw_wordW h1 h2]
    simp only [hG, bG, mul_assoc]
  have e2 : gw idRel.2 = bG * tbSys.nf c0E := by
    show gw (nfW c0List 1 ++ wordW bList) = _
    rw [gw_append, gw_wordW h1 h2, gw_nfW]
    simp only [bG, c0E, Sys.nf]
    simp [ZMod.val_one]
    rfl
  rw [← e1, ← e2]; exact h

end CFSG.LeanEval.Ore.M.G27
