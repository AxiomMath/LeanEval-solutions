module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MLoc.Exist
public import LeanEval.Ore.Sporadic.MWord.Basic
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMThreeAMain

/-!
# The Y442 words and the Monster pair words

`pairsOf w` turns an even Y442 word into the letter-pair list of `MWord.mElt`. Then
`eG (yMc y_w) = fM (mElt (pairsOf w))`, so `yMc` of a Y442 word is an element of `Gmat` given by
the dense word `pairsWord (pairsOf w)` (the objects of the kernel certificates of `MWord`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups CFSG.YGroups.Y443
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA CFSG.LeanEval.Ore.MWord
open CFSG.Certificates.CosetEnumeration (evalWord evalWord_nil evalWord_cons evalWord_append)

/-- consecutive pairs of an even-length word -/
@[expose] def pairsOf : List ℕ → List (ℕ × ℕ)
  | a :: b :: r => (a, b) :: pairsOf r
  | _ => []

theorem evalWord_y443Tl_pairs :
    ∀ w : List ℕ, w.length % 2 = 0 → evalWord y443Tl w = mElt (pairsOf w)
  | [], _ => by simp [pairsOf, evalWord_nil, mElt_nil]
  | [_], h => by simp at h
  | a :: b :: r, h => by
    rw [evalWord_cons, evalWord_cons, evalWord_y443Tl_pairs r (by simp at h; omega)]
    simp only [pairsOf, mElt_cons, mul_assoc]
    rfl

theorem eG_evalWord_refT (hG : Gmat = AutO) (w : List ℕ) :
    eG (evalWord (refT hG) w) = fM (evalWord y443Tl w) := by
  induction w with
  | nil => simp [evalWord_nil]
  | cons c w ih =>
    rw [evalWord_cons, evalWord_cons, map_mul, map_mul, ih]
    have hc : eG (refT hG c) = fM (y443Tl c) :=
      (CFSG.YGroups.Y443.griessEquivGmat hG).apply_symm_apply _
    rw [hc]

/-- the Monster element of `yMc` of an even Y442 word, as the dense word of its pair list -/
theorem eG_yMc_yWordC (w : List ℕ) (hl : w.length % 2 = 0) (hw : ∀ c ∈ w, c < 11) :
    eG (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (yWordC w hl hw)) =
      fM (mElt (pairsOf w)) := by
  have h1 : yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (yWordC w hl hw) =
      evalWord (refT CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) w :=
    yM_evalWord _ w hw
  rw [h1, eG_evalWord_refT, evalWord_y443Tl_pairs w hl]

theorem mElt_flatten_replicate (P : List (ℕ × ℕ)) (n : ℕ) :
    mElt (List.replicate n P).flatten = mElt P ^ n := by
  induction n with
  | zero => simp [mElt_nil]
  | succ n ih => simp [List.replicate_succ, mElt_append, ih, pow_succ']

/-- `t3A = eG zetaM` is `fM (mElt (pairs yVWord))^17` -/
theorem eG_zetaM :
    eG (zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) =
      fM (mElt (pairsOf yVWord)) ^ 17 := by
  rw [zetaM_eq, map_pow, map_pow, eG_yMc_yWordC yVWord (by decide) (by decide)]

/-- the lifts `yMc y * ζ^k`: the Monster element of an explicit pair list. This is the form of the
witness statements `fM (mElt PS) ∈ commutatorSet Gmat`. -/
theorem eG_lift (w : List ℕ) (hl : w.length % 2 = 0) (hw : ∀ c ∈ w, c < 11) (k : ℕ) :
    eG (yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (yWordC w hl hw) *
        zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ k) =
      fM (mElt (pairsOf w ++ (List.replicate (17 * k) (pairsOf yVWord)).flatten)) := by
  rw [map_mul, map_pow, eG_yMc_yWordC w hl hw, eG_zetaM, ← pow_mul, mElt_append,
    mElt_flatten_replicate, map_mul, map_pow, mul_comm 17 k]

end CFSG.LeanEval.Ore.M
