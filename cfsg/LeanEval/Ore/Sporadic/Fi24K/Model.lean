module

public import CFSG.Sporadic.Fi24.ExtFi23
public import CFSG.Sporadic.Fi24.Simple
public import LeanEval.Ore.Sporadic.Fusion.Cert

/-!
# Fi24': the subgroup `M ≅ Fi23` as explicit words, and the fusion interface

`M = stabilizer J root` in the 306936-point action of `J = Fi24'`.  `mGen0, mGen1 ∈ M` are the
explicit words `extWord localWords[i]` (letters `gs 2 … gs 12`); `fi23EquivM` sends them to the
Fi23 generators `a, b`.  Hence every Fi23 word `w` has the explicit Fi24 word
`extWord (w.flatMap …)` in `M` corresponding to it.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24K

open CFSG.Sporadic.Fi24 CFSG.Sporadic.Fi24.Native CFSG.Sporadic.Th CFSG.Sporadic.Th.Native

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Letter of an Fi23 word (`0 ↦ a`, otherwise `b`) as an element of `M`. -/
@[expose] noncomputable def liftLetter (x : ℕ) : M := if x = 0 then mGen0 else mGen1

/-- The element of `M` given by an Fi23 word in `a, b`. -/
@[expose] noncomputable def liftM (w : List ℕ) : M := (w.map liftLetter).prod

/-- The Fi24 word (letters `±3 … ±13`) of an Fi23 word. -/
@[expose] def liftWord (w : List ℕ) : List ℤ :=
  w.flatMap fun x => if x = 0 then localWords[0]! else localWords[1]!

theorem fi23EquivM_liftM (w : List ℕ) : fi23EquivM (liftM w) = CFSG.Sporadic.Fi23.wordJ w := by
  induction w with
  | nil => simp only [liftM, CFSG.Sporadic.Fi23.wordJ, List.map_nil, List.prod_nil, map_one]
  | cons x w ih =>
    simp only [liftM, CFSG.Sporadic.Fi23.wordJ, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    have h : fi23EquivM (liftLetter x) = if x = 0 then CFSG.Sporadic.Fi23.a else CFSG.Sporadic.Fi23.b := by
      unfold liftLetter
      split_ifs
      · exact fi23EquivM_mGen0
      · exact fi23EquivM_mGen1
    rw [ih, h]

theorem extWord_append (u v : List ℤ) : extWord (u ++ v) = extWord u * extWord v := by
  unfold extWord wordG
  rw [List.map_append, List.prod_append]

theorem liftM_val (w : List ℕ) : ((liftM w : M) : J) = extWord (liftWord w) := by
  induction w with
  | nil => simp [liftM, liftWord, extWord, wordG]
  | cons x w ih =>
    unfold liftM at *
    rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]
    unfold liftWord
    rw [List.flatMap_cons, extWord_append]
    have h : ((liftLetter x : M) : J) = extWord (if x = 0 then localWords[0]! else localWords[1]!) := by
      unfold liftLetter
      split_ifs
      · rfl
      · rfl
    rw [h]

end CFSG.LeanEval.Ore.Fi24K
