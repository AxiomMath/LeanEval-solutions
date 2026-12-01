module

public import LeanEval.Ore.Sporadic.MLoc.G27.Data

/-!
# G27: the generator words `hG`, `bG` as 12-point actions

Defines the letters `letD`, words `wordG`/`wordD` and the elements `hG`, `bG` of `Gmat`, together with the proof that they act as the explicit literals `DhLit`, `DbLit` (`isAct_hG`, `isAct_bG`).  This is the bridge between the `Gmat` generators and the decidable (`decide +kernel`) permutation data used for order-27 elements.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.G27

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated

/-- letter `i < 4`: `b₁, b₂, b₁⁻¹, b₂⁻¹` (corpus `letterG`) -/
@[expose] def letD (i : ℕ) : ActD 12 :=
  if i = 0 then DLet0 else if i = 1 then DLet1 else if i = 2 then DLet2 else DLet3

theorem isAct_let0 : IsAct tbSys tbb₁ DLet0 := by
  have h := isAct_b₁
  have e : toD (_root_.Timmesfeld.M3B.Da ()) = DLet0 := by decide +kernel
  rwa [e] at h

theorem isAct_let1 : IsAct tbSys tbb₂ DLet1 := by
  have h := isAct_b₂
  have e : toD (_root_.Timmesfeld.M3B.Db ()) = DLet1 := by decide +kernel
  rwa [e] at h

theorem isAct_let2 : IsAct tbSys tbb₁⁻¹ DLet2 :=
  isAct_let0.inv_of_comp tbSys_good (by decide +kernel)

theorem isAct_let3 : IsAct tbSys tbb₂⁻¹ DLet3 :=
  isAct_let1.inv_of_comp tbSys_good (by decide +kernel)

theorem isAct_letter' {a : ℕ} (ha : a < 4) : IsAct tbSys (letterG a) (letD a) := by
  interval_cases a
  · exact isAct_let0
  · exact isAct_let1
  · exact isAct_let2
  · exact isAct_let3

/-- corpus product of the letters of `l`, in the given order -/
@[expose] noncomputable def wordG : List ℕ → Gmat
  | [] => 1
  | a :: l => letterG a * wordG l

@[expose] noncomputable def wordD : List ℕ → ActD 12
  | [] => idD 12
  | a :: l => comp tbSys.B (letD a) (wordD l)

theorem isAct_wordG : ∀ l : List ℕ, (∀ a ∈ l, a < 4) → IsAct tbSys (wordG l) (wordD l)
  | [], _ => by
    rw [wordG, wordD]
    exact isAct_one tbSys
  | a :: l, h => by
    rw [wordG, wordD]
    exact (isAct_letter' (h a List.mem_cons_self)).mul tbSys_good
      (isAct_wordG l fun b hb => h b (List.mem_cons_of_mem _ hb))

@[expose] noncomputable def hG : Gmat := wordG hList
@[expose] noncomputable def bG : Gmat := wordG bList

theorem wordD_h : wordD hList = DhLit := by decide +kernel
theorem wordD_b : wordD bList = DbLit := by decide +kernel

theorem isAct_hG : IsAct tbSys hG DhLit := by
  have := isAct_wordG hList (by decide)
  rwa [wordD_h] at this

theorem isAct_bG : IsAct tbSys bG DbLit := by
  have := isAct_wordG bList (by decide)
  rwa [wordD_b] at this

end CFSG.LeanEval.Ore.M.G27
