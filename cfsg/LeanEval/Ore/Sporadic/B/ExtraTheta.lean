module

public import LeanEval.Ore.Sporadic.Local.BA.Final
public import LeanEval.Ore.Sporadic.Local.XData

/-!
# B piece A: `θ` on signed words in `gH`, and conjugacy checks in `Co2` by row bitmasks
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.Sporadic.B.Extra

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc CFSG.LeanEval.Ore.Sporadic.Local.BA CFSG.Blueprint
  CFSG.Blueprint.NativeSporadic

/-- the `Co2`-word of a signed word in `gH` -/
@[expose] def flatW (w : SW 2) : List ℕ :=
  w.flatMap fun x => if x.2 then invW (wordCo2 x.1) else wordCo2 x.1

/-- Evaluating a concatenation of Co2 generator words is the product of the evaluations. -/
theorem evalWord_append (L L' : List ℕ) : evalWord (L ++ L') = evalWord L * evalWord L' := by
  simp [evalWord, List.map_append, List.prod_append]

/-- Every evaluated word in the free-monoid model lies in the subgroup `KB` of the Baby Monster. -/
theorem eval_mem_KB (w : SW 2) : xdataCarrierB.eval w ∈ CFSG.Monster.B.KB := by
  induction w with
  | nil => simp [XData.eval]; exact CFSG.Monster.B.KB.one_mem
  | cons x w ih =>
    simp only [XData.eval, List.map_cons, List.prod_cons] at ih ⊢
    refine CFSG.Monster.B.KB.mul_mem ?_ ih
    simp only [XData.letter]
    split_ifs
    · exact CFSG.Monster.B.KB.inv_mem (xdataCarrierB_gH_mem x.1)
    · exact xdataCarrierB_gH_mem x.1

/-- Flattening a signed word `x :: w` to a Co2 generator word prepends the (inverted if the sign is
set) generator word of the first letter. -/
theorem flatW_cons (x : Fin 2 × Bool) (w : SW 2) :
    flatW (x :: w) = (if x.2 then invW (wordCo2 x.1) else wordCo2 x.1) ++ flatW w := by
  rw [flatW, List.flatMap_cons]; rfl

/-- Evaluating a concatenation of Co2 words in `Co2` is the product of the evaluations. -/
theorem evalWordCo2_append (L L' : List ℕ) :
    evalWordCo2 (L ++ L') = evalWordCo2 L * evalWordCo2 L' := evalWord_append L L'

/-- Every signed letter of the carrier lies in the subgroup `KB` of the Baby Monster. -/
theorem letter_mem_KB (x : Fin 2 × Bool) : xdataCarrierB.letter x ∈ CFSG.Monster.B.KB := by
  simp only [XData.letter]; split_ifs
  · exact CFSG.Monster.B.KB.inv_mem (xdataCarrierB_gH_mem x.1)
  · exact xdataCarrierB_gH_mem x.1

/-- The isomorphism `θ : KB → Co2` sends a signed generator letter to the evaluation of the
corresponding Co2 generator word (inverted when the sign is set). -/
theorem theta_letter (x : Fin 2 × Bool) :
    thetaCarrierB ⟨xdataCarrierB.letter x, letter_mem_KB x⟩ =
      evalWordCo2 (if x.2 then invW (wordCo2 x.1) else wordCo2 x.1) := by
  obtain ⟨k, b⟩ := x
  cases b
  · exact thetaCarrierB_gH k
  · have : (⟨xdataCarrierB.letter (k, true), letter_mem_KB (k, true)⟩ : CFSG.Monster.B.KB) =
        (⟨xdataCarrierB.gH k, xdataCarrierB_gH_mem k⟩)⁻¹ := rfl
    rw [this, map_inv, thetaCarrierB_gH]
    exact (evalWord_invW _).symm

/-- The isomorphism `θ : KB → Co2` sends the evaluation of a signed word `w` to the evaluation in
`Co2` of its flattening `flatW w`. -/
theorem theta_eval (w : SW 2) :
    thetaCarrierB ⟨xdataCarrierB.eval w, eval_mem_KB w⟩ = evalWordCo2 (flatW w) := by
  induction w with
  | nil =>
    have : (⟨xdataCarrierB.eval [], eval_mem_KB []⟩ : CFSG.Monster.B.KB) = 1 := rfl
    rw [this, map_one]; rfl
  | cons x w ih =>
    have e : (⟨xdataCarrierB.eval (x :: w), eval_mem_KB (x :: w)⟩ : CFSG.Monster.B.KB) =
        ⟨xdataCarrierB.letter x, letter_mem_KB x⟩ * ⟨xdataCarrierB.eval w, eval_mem_KB w⟩ := by
      apply Subtype.ext
      show ((x :: w).map xdataCarrierB.letter).prod = _
      rw [List.map_cons, List.prod_cons]; rfl
    rw [e, map_mul, ih, theta_letter, flatW_cons, evalWordCo2_append]

/-- a conjugacy in `Co2` certified by row bitmasks -/
theorem conj_of_wordL (tw W R : List ℕ) (h : wordL (tw ++ W ++ invW tw) = wordL R) :
    IsConj (evalWordCo2 W) (evalWordCo2 R) := by
  refine isConj_iff.2 ⟨evalWordCo2 tw, ?_⟩
  have e : evalWordCo2 tw * evalWordCo2 W * (evalWordCo2 tw)⁻¹ = evalWordCo2 (tw ++ W ++ invW tw) := by
    rw [evalWordCo2_append, evalWordCo2_append]
    congr 1
    exact (evalWord_invW tw).symm
  rw [e]
  apply eps_injective
  apply Units.ext
  rw [evalWordCo2, evalWordCo2, coe_eps_eval, coe_eps_eval, h]

/-- the rows of `θ (gH k)` and `θ (gH k)⁻¹` -/
@[expose] def G0 : List ℕ := [336151, 1119379, 2542727, 72480, 354300, 2542755, 1115459, 1109480, 67561, 1321542, 3277332, 3299708, 362748, 3332356, 1319663, 3382588, 274564, 1516284, 28823, 2821956, 3278334, 1221183]
@[expose] def G1 : List ℕ := [1987557, 4048821, 1700115, 3828035, 3090723, 3939124, 4078378, 1514511, 3681360, 2123579, 2711550, 702818, 1508714, 1530062, 1913430, 3035479, 1810517, 57367, 3533781, 1058757, 586402, 3585881]
@[expose] def G0i : List ℕ := [336151, 1119379, 2542727, 72480, 354300, 2542755, 1115459, 1109480, 67561, 1321542, 3277332, 3299708, 362748, 3332356, 1319663, 3382588, 274564, 1516284, 28823, 2821956, 3278334, 1221183]
@[expose] def G1i : List ℕ := [3547401, 3436296, 3153244, 1407374, 2312599, 61107, 123034, 718172, 2274983, 3808087, 2820433, 2820446, 957701, 845403, 1449246, 647567, 2995692, 4105334, 52650, 649343, 3828585, 1953103]

set_option maxRecDepth 400000 in
theorem wordL_G0 : wordL (wordCo2 0) = G0 := by decide +kernel
set_option maxRecDepth 400000 in
theorem wordL_G1 : wordL (wordCo2 1) = G1 := by decide +kernel
set_option maxRecDepth 400000 in
/-- The matrix rows of the inverse of the first generator word are the stored table `G0i`. -/
theorem wordL_G0i : wordL (invW (wordCo2 0)) = G0i := by decide +kernel
set_option maxRecDepth 400000 in
/-- The matrix rows of the inverse of the second generator word are the stored table `G1i`. -/
theorem wordL_G1i : wordL (invW (wordCo2 1)) = G1i := by decide +kernel

/-- the rows of `θ` of a letter -/
@[expose] def rowsOf (x : Fin 2 × Bool) : List ℕ :=
  if (x.1 : ℕ) = 0 then (if x.2 then G0i else G0) else (if x.2 then G1i else G1)

/-- The matrix rows of a signed generator letter (as a Co2 word) are the row table `rowsOf x`. -/
theorem wordL_letter (x : Fin 2 × Bool) :
    wordL (if x.2 then invW (wordCo2 x.1) else wordCo2 x.1) = rowsOf x := by
  obtain ⟨k, b⟩ := x
  fin_cases k <;> cases b <;> simp [rowsOf, wordL_G0, wordL_G1, wordL_G0i, wordL_G1i]

/-- The row representation `wordL L` of any word has exactly 22 rows. -/
theorem len_wordL (L : List ℕ) : (wordL L).length = 22 := by
  rw [wordL]
  suffices ∀ acc : List ℕ, acc.length = 22 → (L.foldl (fun acc l => mulL acc (letterL l)) acc).length = 22 from
    this _ len_id
  induction L with
  | nil => intro acc h; exact h
  | cons l L ih => intro acc h; exact ih _ (by simp [mulL, h])

/-- the rows of `θ` of a signed word, letter by letter -/
@[expose] def rowsW (w : SW 2) : List ℕ := w.foldl (fun acc x => mulL acc (rowsOf x)) idL

/-- The row table of a signed letter has exactly 22 rows. -/
theorem len_rowsOf (x : Fin 2 × Bool) : (rowsOf x).length = 22 := by
  rw [← wordL_letter]; exact len_wordL _

/-- The bit-matrix of the rows of a signed letter equals the product of the bit-matrices of the
letters of its generator word. -/
theorem bitM_rowsOf (x : Fin 2 × Bool) : bitM (rowsOf x) =
    ((if x.2 then invW (wordCo2 x.1) else wordCo2 x.1).map fun l => bitM (letterL l)).prod := by
  rw [← wordL_letter, bitM_wordL]

/-- The product of a `flatMap` over a list in a monoid is the product of the products of the pieces. -/
theorem prod_flatMap' {α M : Type*} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]

/-- The bit-matrix of the rows of the flattened word `flatW w` agrees with that of `rowsW w`. -/
theorem bitM_rowsW (w : SW 2) : bitM (wordL (flatW w)) = bitM (rowsW w) := by
  rw [bitM_wordL, flatW, List.map_flatMap, prod_flatMap']
  have hf : ∀ acc : List ℕ, acc.length = 22 →
      bitM (w.foldl (fun acc x => mulL acc (rowsOf x)) acc) = bitM acc * (w.map fun x => bitM (rowsOf x)).prod := by
    induction w with
    | nil => intro acc _; simp
    | cons x w ih =>
      intro acc hacc
      rw [List.foldl_cons, ih _ (by simp [mulL, hacc]), bitM_mulL _ _ (len_rowsOf x), List.map_cons,
        List.prod_cons, mul_assoc]
  rw [rowsW, hf _ len_id, bitM_id, one_mul]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [bitM_rowsOf]

/-- The row table `rowsW w` of any signed word has exactly 22 rows. -/
theorem len_rowsW (w : SW 2) : (rowsW w).length = 22 := by
  rw [rowsW]
  suffices ∀ acc : List ℕ, acc.length = 22 → (w.foldl (fun acc x => mulL acc (rowsOf x)) acc).length = 22 from
    this _ len_id
  induction w with
  | nil => intro acc h; exact h
  | cons x w ih => intro acc h; exact ih _ (by simp [mulL, h])

/-- conjugacy of `θ` of a signed word, certified with the precomputed rows -/
theorem conj_of_rows (tw : List ℕ) (w : SW 2) (R : List ℕ)
    (h : mulL (mulL (wordL tw) (rowsW w)) (wordL (invW tw)) = wordL R) :
    IsConj (evalWordCo2 (flatW w)) (evalWordCo2 R) := by
  refine isConj_iff.2 ⟨evalWordCo2 tw, ?_⟩
  have e : evalWordCo2 tw * evalWordCo2 (flatW w) * (evalWordCo2 tw)⁻¹ =
      evalWordCo2 (tw ++ flatW w ++ invW tw) := by
    rw [evalWordCo2_append, evalWordCo2_append]
    congr 1
    exact (evalWord_invW tw).symm
  rw [e]
  apply eps_injective
  apply Units.ext
  rw [evalWordCo2, evalWordCo2, coe_eps_eval, coe_eps_eval, bitM_wordL, List.map_append, List.map_append,
    List.prod_append, List.prod_append, ← bitM_wordL, ← bitM_wordL, ← bitM_wordL, bitM_rowsW,
    ← bitM_mulL _ _ (len_rowsW w), ← bitM_mulL _ _ (len_wordL _), h]

/-- If the row table of a signed word `w` is the identity, then the flattened Co2 word evaluates to
`1`. -/
theorem eval_one_of_rows (w : SW 2) (h : rowsW w = idL) : evalWordCo2 (flatW w) = 1 := by
  apply eps_injective
  apply Units.ext
  rw [evalWordCo2, coe_eps_eval, bitM_rowsW, h, bitM_id]
  exact (congrArg Units.val (map_one eps)).symm

/-- If the row table of a signed word `w` is the identity, then its evaluation lies in the carrier
`E` (the kernel of `θ`). -/
theorem eval_mem_E_of_rows (w : SW 2) (h : rowsW w = idL) : xdataCarrierB.eval w ∈ xdataCarrierB.E :=
  (thetaCarrierB_eq_one ⟨_, eval_mem_KB w⟩).1 (by rw [theta_eval]; exact eval_one_of_rows w h)

end CFSG.LeanEval.Ore.Sporadic.B.Extra
