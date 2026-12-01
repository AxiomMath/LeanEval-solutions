module

public import LeanEval.Ore.Sporadic.Fi22b.ClassWords
public import LeanEval.Ore.Sporadic.Fi22b.ClassUCode

/-!
# Fi22:2: outer representatives as single words

Letters: `0 = fi22U`, `k + 1 = lt k` (`1 = g0, 2 = g0⁻¹, 3 = g1, 4 = g1⁻¹`).  The representative
`repXP W` is the left-to-right product of the letters; `repXC W` is its packed code.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Monster.B.Fischer

/-- The letters: `0` is `fi22U`, `k + 1` is `lt k`. -/
@[expose] noncomputable def xlt (k : ℕ) : P := if k = 0 then fi22U else lt (k - 1)

/-- Packed codes of the letters. -/
@[expose] noncomputable def xgen9 (k : ℕ) : ℕ := if k = 0 then cU else gen9 (k - 1)

theorem xgen9_pr (k : ℕ) : PR (xgen9 k) (xlt k) := by
  unfold xgen9 xlt
  split
  · exact cU_pr
  · exact gen9_pr _

/-- The representative of a word (left to right). -/
@[expose] noncomputable def repXP (W : List ℕ) : P := W.foldl (fun acc k => acc * xlt k) 1

/-- Packed code of the representative. -/
@[expose] noncomputable def repXC (W : List ℕ) : ℕ := W.foldl (fun acc k => mc acc (xgen9 k)) idC

theorem repXC_pr (W : List ℕ) : PR (repXC W) (repXP W) := by
  unfold repXC repXP
  suffices h : ∀ (w : List ℕ) (a : ℕ) (A : P), PR a A →
      PR (w.foldl (fun acc k => mc acc (xgen9 k)) a) (w.foldl (fun acc k => acc * xlt k) A) from
    h W idC 1 idC_pr
  intro w
  induction w with
  | nil => intro a A h; exact h
  | cons k w ih => intro a A h; exact ih _ _ (mc_pr h (xgen9_pr _))

end CFSG.LeanEval.Ore.Fi22S
