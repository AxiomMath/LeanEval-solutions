module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5Reps
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyCode
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkA
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF5HyChkH
public import LeanEval.Ore.Sporadic.M3B.Normal3.Gens

/-!
# `pair_cover_data`, leaf H: words in the generators `h0, h1, h2` of `H = C(y1)`

`hEl l` (`l < 6`: `h0, h1, h2` and inverses), `Hg w`, their codes, membership in `ρ(H0)`, commutation with `y1`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix
open CFSG.LeanEval.Ore.M3B.N3 (Wg Wc mm cMat cId cMat_Wg cMat_mul cMat_inj cId_ok Wg_mem)

local notation "Mat" => Matrix (Fin 12) (Fin 12) (ZMod 3)
local notation "GL12" => GL (Fin 12) (ZMod 3)

/-! ### Word evaluation at the level of packed codes -/

theorem cMat_y1 : cMat ((y1 : GL12) : Mat) = cY1 := by
  rw [y1, cMat_Wg _ wY1_letters, cY1_ok]

theorem cMat_repA (k : ℕ) (hk : k < 4) : cMat ((repA k : GL12) : Mat) = cAL.getD k 0 := by
  rw [repA, cMat_Wg _ (wA_letters k hk), cAL_ok k hk]

/-- the letters `0..5`: `h0, h1, h2` and the elements given by the inverse words -/
noncomputable def hEl (l : ℕ) : GL12 := if l < 3 then Wg (hWd l) else Wg (invW (hWd (l - 3)))

theorem cMat_hEl (l : ℕ) (hl : l < 6) : cMat ((hEl l : GL12) : Mat) = cHL.getD l 0 := by
  unfold hEl
  have h1 := hLetters l hl
  have h2 := hCodes_ok l hl
  split_ifs at h1 h2 ⊢
  · rw [cMat_Wg _ h1, h2]
  · rw [cMat_Wg _ h1, h2]

/-- evaluation of a word in the letters `0..5` -/
noncomputable def Hg (w : List ℕ) : GL12 := w.foldl (fun r l => r * hEl l) 1

theorem cMat_Hg_aux (w : List ℕ) (hw : ∀ l ∈ w, l < 6) :
    ∀ (r : GL12) (c : ℕ), cMat (r : Mat) = c →
      cMat ((w.foldl (fun r l => r * hEl l) r : GL12) : Mat) =
        w.foldl (fun c l => mm c (cHL.getD l 0)) c := by
  induction w with
  | nil => intro r c h; exact h
  | cons l w ih =>
    intro r c h
    simp only [List.foldl_cons]
    refine ih (fun x hx => hw x (by simp [hx])) _ _ ?_
    rw [Units.val_mul, cMat_mul, h, cMat_hEl l (hw l (by simp))]

theorem cMat_Hg (w : List ℕ) (hw : ∀ l ∈ w, l < 6) : cMat ((Hg w : GL12) : Mat) = Hc w :=
  cMat_Hg_aux w hw 1 cId (by rw [Units.val_one]; exact cId_ok)

theorem hEl_mem (R : Subgroup GL12) (h1 : gen1 ∈ R) (h2 : gen2 ∈ R) (h3 : gen3 ∈ R)
    (l : ℕ) : hEl l ∈ R := by
  unfold hEl; split_ifs <;> exact Wg_mem R h1 h2 h3 _

theorem Hg_mem (R : Subgroup GL12) (h1 : gen1 ∈ R) (h2 : gen2 ∈ R) (h3 : gen3 ∈ R)
    (w : List ℕ) : Hg w ∈ R := by
  have : ∀ (r : GL12) (w : List ℕ), r ∈ R → w.foldl (fun r l => r * hEl l) r ∈ R := by
    intro r w
    induction w generalizing r with
    | nil => exact id
    | cons l w ih => intro hr; exact ih _ (R.mul_mem hr (hEl_mem R h1 h2 h3 l))
  exact this 1 w R.one_mem

theorem hEl_comm (l : ℕ) (hl : l < 6) : hEl l * y1 = y1 * hEl l := by
  apply Units.ext
  apply cMat_inj
  rw [Units.val_mul, Units.val_mul, cMat_mul, cMat_mul, cMat_hEl l hl, cMat_y1]
  exact hEl_comm_code l hl

theorem Hg_comm (w : List ℕ) (hw : ∀ l ∈ w, l < 6) : Hg w * y1 = y1 * Hg w := by
  have : ∀ (r : GL12) (w : List ℕ), (∀ l ∈ w, l < 6) → r * y1 = y1 * r →
      (w.foldl (fun r l => r * hEl l) r) * y1 = y1 * (w.foldl (fun r l => r * hEl l) r) := by
    intro r w
    induction w generalizing r with
    | nil => intro _ h; exact h
    | cons l w ih =>
      intro hw h
      refine ih _ (fun x hx => hw x (by simp [hx])) ?_
      calc r * hEl l * y1 = r * (hEl l * y1) := by group
        _ = r * (y1 * hEl l) := by rw [hEl_comm l (hw l (by simp))]
        _ = (r * y1) * hEl l := by group
        _ = y1 * r * hEl l := by rw [h]
        _ = y1 * (r * hEl l) := by group
  exact this 1 w hw (by simp)

end CFSG.LeanEval.Ore.M
