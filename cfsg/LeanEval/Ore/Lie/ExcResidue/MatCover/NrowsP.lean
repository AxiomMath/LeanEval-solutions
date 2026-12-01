module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Bits4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.PackP

/-!
# `Nstd4` as packed rows

`NrowsP L` is the packed block-diagonal matrix of companion matrices of the keys of `L`, built by
arithmetic on bitmasks; `bitMatP_NrowsP` identifies it with `NstdL4` (see `NrowsP2`).
-/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue.MatCover4

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Rows of the companion matrix of the pair polynomial `p` (width `dg4 p`). -/
@[expose] def blockRows (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  (List.range (dg4 p)).map fun i =>
    ((if 1 ≤ i then 2 ^ (i - 1) else 0) ^^^ (if p.1.testBit i then 2 ^ (dg4 p - 1) else 0),
     if p.2.testBit i then 2 ^ (dg4 p - 1) else 0)

/-- Packed block-diagonal matrix of the companion matrices of the keys. -/
@[expose] def NrowsP : List ℕ → List (ℕ × ℕ)
  | [] => []
  | k :: L => blockRows (kPoly4 k) ++
      (NrowsP L).map fun r => (r.1 <<< dg4 (kPoly4 k), r.2 <<< dg4 (kPoly4 k))

/-- Entry formula of the block-diagonal matrix on naturals. -/
@[expose] def blockEntry : List ℕ → ℕ → ℕ → GF4
  | [], _, _ => 0
  | k :: L, x, y =>
    if x < dg4 (kPoly4 k) ∧ y < dg4 (kPoly4 k) then
      cmE4 (dg4 (kPoly4 k)) (fun i => cf (kPoly4 k).1 (kPoly4 k).2 i) x y
    else if dg4 (kPoly4 k) ≤ x ∧ dg4 (kPoly4 k) ≤ y then
      blockEntry L (x - dg4 (kPoly4 k)) (y - dg4 (kPoly4 k))
    else 0

lemma length_blockRows (p : ℕ × ℕ) : (blockRows p).length = dg4 p := by
  simp [blockRows]

lemma testBit_row_lo (x y d : ℕ) (a : Bool) :
    ((if 1 ≤ x then 2 ^ (x - 1) else 0) ^^^ (if a then 2 ^ (d - 1) else 0)).testBit y =
      (decide (1 ≤ x ∧ x - 1 = y) != (a && decide (d - 1 = y))) := by
  by_cases h1 : 1 ≤ x <;> cases a <;>
    simp [Nat.testBit_xor, Nat.testBit_two_pow, h1, eq_comm]

lemma testBit_row_hi (y d : ℕ) (a : Bool) :
    (if a then 2 ^ (d - 1) else 0).testBit y = (a && decide (d - 1 = y)) := by
  cases a <;> simp [Nat.testBit_two_pow, eq_comm]

lemma cf_blockRows (p : ℕ × ℕ) (x y : ℕ) :
    cf ((blockRows p).getD x (0, 0)).1 ((blockRows p).getD x (0, 0)).2 y =
      if x < dg4 p ∧ y < dg4 p then
        cmE4 (dg4 p) (fun i => cf p.1 p.2 i) x y else 0 := by
  by_cases hx : x < dg4 p
  · have hget : (blockRows p).getD x (0, 0) =
        ((if 1 ≤ x then 2 ^ (x - 1) else 0) ^^^ (if p.1.testBit x then 2 ^ (dg4 p - 1) else 0),
         if p.2.testBit x then 2 ^ (dg4 p - 1) else 0) := by
      simp [blockRows, List.getD_eq_getElem?_getD, hx]
    rw [hget]
    unfold cf
    simp only [testBit_row_lo, testBit_row_hi]
    by_cases hy : y < dg4 p
    · simp only [hx, hy, and_self, if_true, cmE4]
      have hxd : x ≠ dg4 p := by omega
      by_cases hP : x = y + 1
      · have hQ : ¬ y + 1 = dg4 p := by omega
        have e1 : 1 ≤ x ∧ x - 1 = y := by omega
        have e3 : ¬ dg4 p - 1 = y := by omega
        cases p.1.testBit x <;> cases p.2.testBit x <;> simp [hP, hQ, e1, e3, hxd]
      · by_cases hQ : y + 1 = dg4 p
        · have e1 : ¬ (1 ≤ x ∧ x - 1 = y) := by omega
          have e3 : dg4 p - 1 = y := by omega
          cases p.1.testBit x <;> cases p.2.testBit x <;> simp [hP, hQ, e1, e3, hxd]
        · have e1 : ¬ (1 ≤ x ∧ x - 1 = y) := by omega
          have e3 : ¬ dg4 p - 1 = y := by omega
          cases p.1.testBit x <;> cases p.2.testBit x <;> simp [hP, hQ, e1, e3, hxd]
    · have e1 : ¬ (1 ≤ x ∧ x - 1 = y) := by omega
      have e3 : ¬ dg4 p - 1 = y := by omega
      simp [hy, e1, e3]
  · have : (blockRows p).getD x (0, 0) = (0, 0) :=
      List.getD_eq_default _ _ (by rw [length_blockRows]; omega)
    rw [this]; simp [hx, cf]


lemma cf_shiftLeft (a b d y : ℕ) :
    cf (a <<< d) (b <<< d) y = if d ≤ y then cf a b (y - d) else GF4.z := by
  unfold cf
  simp only [Nat.testBit_shiftLeft]
  by_cases h : d ≤ y <;> simp [h]

lemma cf_NrowsP : ∀ (L : List ℕ) (x y : ℕ),
    cf ((NrowsP L).getD x (0, 0)).1 ((NrowsP L).getD x (0, 0)).2 y = blockEntry L x y
  | [], x, y => by simp [NrowsP, blockEntry, cf]
  | k :: L, x, y => by
    have ih := cf_NrowsP L
    simp only [NrowsP, blockEntry]
    by_cases hx : x < dg4 (kPoly4 k)
    · have : (blockRows (kPoly4 k) ++ (NrowsP L).map fun r =>
          (r.1 <<< dg4 (kPoly4 k), r.2 <<< dg4 (kPoly4 k))).getD x (0, 0) =
          (blockRows (kPoly4 k)).getD x (0, 0) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [length_blockRows]; exact hx)]
      rw [this, cf_blockRows]
      by_cases hy : y < dg4 (kPoly4 k)
      · simp [hx, hy]
      · simp [hx, hy]
    · have hlen : (blockRows (kPoly4 k)).length ≤ x := by rw [length_blockRows]; omega
      have : (blockRows (kPoly4 k) ++ (NrowsP L).map fun r =>
          (r.1 <<< dg4 (kPoly4 k), r.2 <<< dg4 (kPoly4 k))).getD x (0, 0) =
          ((NrowsP L).map fun r =>
          (r.1 <<< dg4 (kPoly4 k), r.2 <<< dg4 (kPoly4 k))).getD (x - dg4 (kPoly4 k)) (0, 0) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right hlen, length_blockRows]
      have hmap : ((NrowsP L).map fun r =>
          (r.1 <<< dg4 (kPoly4 k), r.2 <<< dg4 (kPoly4 k))).getD (x - dg4 (kPoly4 k)) (0, 0) =
          (((NrowsP L).getD (x - dg4 (kPoly4 k)) (0, 0)).1 <<< dg4 (kPoly4 k),
           ((NrowsP L).getD (x - dg4 (kPoly4 k)) (0, 0)).2 <<< dg4 (kPoly4 k)) := by
        by_cases h : x - dg4 (kPoly4 k) < (NrowsP L).length
        · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
        · have h1 : (NrowsP L).getD (x - dg4 (kPoly4 k)) (0, 0) = (0, 0) :=
            List.getD_eq_default _ _ (by omega)
          have h2 : ((NrowsP L).map fun r =>
              (r.1 <<< dg4 (kPoly4 k), r.2 <<< dg4 (kPoly4 k))).getD (x - dg4 (kPoly4 k)) (0, 0)
              = (0, 0) := List.getD_eq_default _ _ (by simp; omega)
          rw [h1, h2]; simp
      rw [this, hmap, cf_shiftLeft, ih]
      by_cases hy : dg4 (kPoly4 k) ≤ y
      · simp [hx, hy]
      · simp [hx, hy]

end CFSG.LeanEval.Ore.ExcResidue
