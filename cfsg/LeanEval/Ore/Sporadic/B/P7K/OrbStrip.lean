module

public import LeanEval.Ore.Sporadic.B.P7K.OrbDefs
public import LeanEval.Ore.Sporadic.B.P7K.Mats

/-!
# P7K: the matrix with given rows as a strip matrix

`stripsOf R` are the 69 strips of the matrix with rows `R` (padded with zero rows); `matOfRows_eq`
identifies `matOfRows R` with `stripMat (stripsOf R)` provided the strips are well formed
(a kernel-checked fact for the concrete data).
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.KC.BM CFSG.KC.BM.SL

/-- the block (up to 64 rows) of strip `s` -/
@[expose] noncomputable def blockOf (R : List ℕ) (s : ℕ) : List ℕ :=
  ((R ++ List.replicate 4370 0).drop (64 * s)).take (rowsSn 4370 s)

/-- the strips of the matrix with rows `R` -/
@[expose] noncomputable def stripsOf (R : List ℕ) : List ℕ :=
  (List.range 69).map fun s => sob 279680 4370 (blockOf R s) 0 0

theorem stripsOf_length (R : List ℕ) : (stripsOf R).length = 69 := by simp [stripsOf]

theorem getD_pad (R : List ℕ) (k : ℕ) : (R ++ List.replicate 4370 0).getD k 0 = R.getD k 0 := by
  by_cases h : k < R.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · have h2 : R.getD k 0 = 0 := List.getD_eq_default _ _ (by omega)
    rw [h2]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
    split_ifs <;> simp

theorem blockOf_getD (R : List ℕ) {s t : ℕ} (ht : t < rowsSn 4370 s) :
    (blockOf R s).getD t 0 = R.getD (64 * s + t) 0 := by
  unfold blockOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt ht, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD, getD_pad]

theorem matOfRows_eq (R : List ℕ) (hwf : wfMat (stripsOf R) = true)
    (hb : ∀ s < 69, (blockOf R s).length = rowsSn 4370 s) :
    matOfRows R = stripMat (stripsOf R) := by
  funext i j
  have hlm : ((List.range 69).map (blockOf R)).length = 69 := by simp
  have key := rows_of_blocks (F := 279680) (n := 4370) (by norm_num) (by norm_num)
    (R := (List.range 69).map (blockOf R)) (S := stripsOf R) (by rwa [← wfMat_eq])
    (fun s hs => by
      refine ⟨?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by omega)]
        simpa using hb s hs
      · rw [List.getD_eq_getElem _ _ (by omega),
          List.getD_eq_getElem _ _ (by rw [stripsOf_length]; omega)]
        simp [stripsOf]) i.2
  obtain ⟨-, hbit⟩ := key
  have hi : i.1 / 64 < 69 := by omega
  have e : ((List.map (blockOf R) (List.range 69)).getD (i.1 / 64) []).getD (i.1 % 64) 0 =
      R.getD i.1 0 := by
    have e0 : (List.map (blockOf R) (List.range 69)).getD (i.1 / 64) [] = blockOf R (i.1 / 64) := by
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    rw [e0, blockOf_getD R (s := i.1 / 64) (t := i.1 % 64) (by rw [rowsSn_eq]; omega)]
    congr 1; omega
  rw [e] at hbit
  simp only [matOfRows, stripMat, lget_eq]
  rw [hbit j.1]

end CFSG.LeanEval.Ore.P7K
