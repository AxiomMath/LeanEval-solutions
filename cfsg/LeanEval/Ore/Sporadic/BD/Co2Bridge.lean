module

public import LeanEval.Ore.Sporadic.Co2.Export
public import LeanEval.Ore.Sporadic.B.ExtraTheta
import all CFSG.Sporadic.Bridge.Co2Surj
import all CFSG.Sporadic.HS.Group
import all LeanEval.Ore.Sporadic.Co2.Inst
import all LeanEval.Ore.Sporadic.Co2.Export
import all LeanEval.Ore.Sporadic.Co2.ExportDefs

/-!
# Baby Monster B-D: the two `Co2` word conventions agree

`Co2M.co2WordElt w` (the Co2 export: letters `0 = a`, `1 = b`, through `eqvD`) equals
`evalWordCo2 (w.map co2Code)` (the B-A words: codes `0 = A`, `2 = B` in the seed matrices).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.SmallF2 CFSG.LeanEval.Ore.Co2M
  CFSG.LeanEval.Ore.Sporadic.Local.BA
open CFSG.Sporadic.Co2.Native (co2Data)

/-- export letter `0 ↦ 0 (A)`, `1 ↦ 2 (B)` -/
@[expose] def co2Code (x : ℕ) : ℕ := if x = 0 then 0 else 2

/-- The first generator matrix of `DD` is the decoded first Co2 seed. -/
theorem mA_eq : mA DD = decode 2 22 1 Co2Seed1 := by
  show decode 2 22 1 CFSG.Sporadic.Co2.Native.seedA = _
  rw [CFSG.Sporadic.Co2Cert.co2SeedA_eq]

/-- The second generator matrix of `DD` is the decoded second Co2 seed. -/
theorem mB_eq : mB DD = decode 2 22 1 Co2Seed2 := by
  show decode 2 22 1 CFSG.Sporadic.Co2.Native.seedB = _
  rw [CFSG.Sporadic.Co2Cert.co2SeedB_eq]

/-- The equivalence `eqvD` sends the generator `ua` to the first generator of `DD`. -/
theorem eqvD_ua : eqvD ua = a DD := by
  apply Subtype.ext; apply Units.ext
  rw [a_val hBD, mA_eq]
  show ua.val.val = _
  rfl

/-- The equivalence `eqvD` sends the generator `ub` to the second generator of `DD`. -/
theorem eqvD_ub : eqvD ub = b DD := by
  apply Subtype.ext; apply Units.ext
  rw [b_val hBD, mB_eq]
  show ub.val.val = _
  rfl

/-- Inverse form of `eqvD_ua`. -/
theorem symm_a : eqvD.symm (a DD) = ua := eqvD.symm_apply_eq.2 eqvD_ua.symm

/-- Inverse form of `eqvD_ub`. -/
theorem symm_b : eqvD.symm (b DD) = ub := eqvD.symm_apply_eq.2 eqvD_ub.symm

/-- The first Co2 generator equals the evaluation of the word `[0]`. -/
theorem co2GenA_eq : co2GenA = evalWordCo2 [0] := by
  show eqvD.symm (a DD) = ua * 1
  rw [mul_one, symm_a]

/-- The second Co2 generator equals the evaluation of the word `[2]`. -/
theorem co2GenB_eq : co2GenB = evalWordCo2 [2] := by
  show eqvD.symm (b DD) = ub * 1
  rw [mul_one, symm_b]

/-- The Co2 element of the empty word is `1`. -/
theorem co2WordElt_nil : co2WordElt [] = 1 := by simp [co2WordElt]

/-- The evaluation of the empty Co2 word is `1`. -/
theorem evalWordCo2_nil : evalWordCo2 [] = 1 := by simp [evalWordCo2, evalWord]; rfl

/-- Recursion step: the Co2 element of `x :: w` is the product of the generator for `x` and that of
`w`. -/
theorem co2WordElt_cons (x : ℕ) (w : List ℕ) :
    co2WordElt (x :: w) = (if x = 0 then co2GenA else co2GenB) * co2WordElt w := by
  simp only [co2WordElt, List.map_cons, List.prod_cons]

/-- The Co2 element of a word equals the evaluation of the word after translating its letters by
`co2Code`. -/
theorem co2WordElt_eq (w : List ℕ) : co2WordElt w = evalWordCo2 (w.map co2Code) := by
  induction w with
  | nil => rw [co2WordElt_nil, List.map_nil, evalWordCo2_nil]
  | cons x w ih =>
    rw [co2WordElt_cons, ih, List.map_cons, show co2Code x :: w.map co2Code = [co2Code x] ++ w.map co2Code
      from rfl, CFSG.LeanEval.Ore.Sporadic.B.Extra.evalWordCo2_append]
    unfold co2Code
    split_ifs
    · rw [co2GenA_eq]
    · rw [co2GenB_eq]

/-- the word in `J DD` -/
noncomputable def wordJ (w : List ℕ) : J DD := (w.map fun x => if x = 0 then a DD else b DD).prod

/-- The word `w`, evaluated in `DD`, is represented by the matrix `wordJ w`. -/
theorem repL_wordJ (w : List ℕ) : RepL DD (evalWL DD w) (wordJ w) := by
  induction w with
  | nil => exact repL_one
  | cons x w ih =>
    show RepL DD (mmL (evalWL DD w) (if x = 0 then DD.colsA.toList else DD.colsB.toList))
      ((if x = 0 then a DD else b DD) * wordJ w)
    split_ifs
    · exact (repL_a hBD).mul ih
    · exact (repL_b hBD).mul ih

/-- The inverse equivalence `eqvD.symm` maps `wordJ w` to the Co2 element of `w`. -/
theorem symm_wordJ (w : List ℕ) : eqvD.symm (wordJ w) = co2WordElt w := by
  induction w with
  | nil => exact map_one _
  | cons x w ih =>
    show eqvD.symm ((if x = 0 then a DD else b DD) * wordJ w) =
      (if x = 0 then co2GenA else co2GenB) * co2WordElt w
    rw [map_mul, ih]
    congr 1
    split_ifs <;> rfl

/-- Specialisation of `symm_wordJ` to the chosen word (witness extracted by `Classical.choose`). -/
theorem symm_choose_eq (w : List ℕ) :
    eqvD.symm (Classical.choose (genL_evalWL hBD w)) = co2WordElt w := by
  rw [RepL.unique (Classical.choose_spec (genL_evalWL hBD w)) (repL_wordJ w) rfl, symm_wordJ]

/-- `co2Rep_eq_word` of the Co2 export, proved (the export statement there is still sorried) -/
theorem co2Rep_eq_word' (i : Fin 60) : co2Rep i = co2WordElt (co2RepWord i) :=
  symm_choose_eq (co2RepWord i)

/-- The `i`th Co2 class representative is the evaluation of its representative word. -/
theorem co2Rep_eq_evalWord (i : Fin 60) :
    co2Rep i = evalWordCo2 ((co2RepWord i).map co2Code) := by
  rw [co2Rep_eq_word', co2WordElt_eq]

end CFSG.LeanEval.Ore.BD
