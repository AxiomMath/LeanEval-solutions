module

public import LeanEval.Ore.Lie.ExcResidue.AdWordC
public import LeanEval.Ore.Lie.ExcResidue.MatCover.GF4

/-!
# Two-plane bitmask evaluation of `layProdK` over `GF4` (E8(4))

A row of a matrix over `GF4` is a pair of `Nat` bitmasks `(lo, hi)`, entry `= lo_j + ω·hi_j`.
Addition is `xor` on both planes; multiplication by `ω` is `(lo,hi) ↦ (hi, lo ^^^ hi)`.
`layProdK τ GF4 L ds = toMat4 n (foldBits4 τ L ds)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag}

/-- entry `j` of the row `(a, b)` -/
@[expose] def gcode (a b j : ℕ) : GF4 :=
  (if a.testBit j then (1 : GF4) else 0) + (if b.testBit j then GF4.w else 0)

@[expose] def addP (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 ^^^ y.1, x.2 ^^^ y.2)

@[expose] def smulP (c : GF4) (x : ℕ × ℕ) : ℕ × ℕ :=
  match c with
  | .z => (0, 0)
  | .o => x
  | .w => (x.2, x.1 ^^^ x.2)
  | .v => (x.1 ^^^ x.2, x.1)

theorem gcode_addP (x y : ℕ × ℕ) (j : ℕ) :
    gcode (addP x y).1 (addP x y).2 j = gcode x.1 x.2 j + gcode y.1 y.2 j := by
  unfold gcode addP
  simp only [Nat.testBit_xor]
  cases x.1.testBit j <;> cases x.2.testBit j <;> cases y.1.testBit j <;> cases y.2.testBit j <;>
    decide

theorem gcode_smulP (c : GF4) (x : ℕ × ℕ) (j : ℕ) :
    gcode (smulP c x).1 (smulP c x).2 j = c * gcode x.1 x.2 j := by
  unfold gcode
  cases c <;> simp only [smulP, Nat.testBit_xor, Nat.zero_testBit] <;>
    by_cases h1 : x.1.testBit j = true <;> by_cases h2 : x.2.testBit j = true <;>
      simp [h1, h2] <;> decide

/-- Matrix from two-plane rows. -/
@[expose] def toMat4 (n : ℕ) (rows : List (ℕ × ℕ)) : Matrix (Fin n) (Fin n) GF4 :=
  Matrix.of fun i j => gcode (rows.getD i (0, 0)).1 (rows.getD i (0, 0)).2 j

theorem foldl_addP_gcode (cond : ℕ → Prop) [DecidablePred cond] (r : ℕ → ℕ × ℕ) (c : GF4) (j : ℕ) :
    ∀ (N : ℕ) (acc : ℕ × ℕ),
      gcode ((List.range N).foldl (fun a k => if cond k then addP a (smulP c (r k)) else a) acc).1
        ((List.range N).foldl (fun a k => if cond k then addP a (smulP c (r k)) else a) acc).2 j =
      gcode acc.1 acc.2 j + ∑ k ∈ Finset.range N, if cond k then c * gcode (r k).1 (r k).2 j else 0 := by
  intro N
  induction N with
  | zero => intro acc; simp
  | succ N ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ,
      ← add_assoc, ← ih]
    by_cases h : cond N
    · simp only [h, if_true, gcode_addP, gcode_smulP]
    · simp [h]

/-- One multiplication step by `1 + c · shift_δ` on two-plane rows. -/
@[expose] def stepBits4 (τ : Tag) (L : List (Fin τ.rank → ℤ)) (δ : Fin τ.rank → ℤ) (c : GF4)
    (rows : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range L.length).map fun i =>
    (List.range L.length).foldl
      (fun a k => if δ + L.getD k 0 = L.getD i 0 then addP a (smulP c (rows.getD k (0, 0))) else a)
      (rows.getD i (0, 0))

theorem stepBits4_mat (L : List (Fin τ.rank → ℤ)) (δ : Fin τ.rank → ℤ) (c : GF4)
    (rows : List (ℕ × ℕ)) :
    toMat4 L.length (stepBits4 τ L δ c rows) = layMatK τ GF4 L δ c * toMat4 L.length rows := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  have hi : i.val < L.length := i.isLt
  have e1 : (stepBits4 τ L δ c rows).getD i (0, 0) =
      (List.range L.length).foldl
        (fun a k => if δ + L.getD k 0 = L.getD i 0 then addP a (smulP c (rows.getD k (0, 0))) else a)
        (rows.getD i (0, 0)) := by
    simp [stepBits4, List.getD_eq_getElem?_getD, hi]
  simp only [toMat4, Matrix.of_apply, e1]
  rw [foldl_addP_gcode (fun k => δ + L.getD k 0 = L.getD i 0) (fun k => rows.getD k (0, 0)) c j]
  simp only [layMatK, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k => if δ + L.getD k 0 = L.getD i 0 then
    c * gcode (rows.getD k (0, 0)).1 (rows.getD k (0, 0)).2 j else 0) L.length]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : L.getD k.val 0 = L.get k := by simp [List.getD_eq_getElem?_getD]
  have hi' : L.getD i.val 0 = L.get i := by simp [List.getD_eq_getElem?_getD]
  rw [hk, hi']
  by_cases h : L.get i = δ + L.get k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun e => h e.symm), if_neg h]

/-- Identity matrix rows. -/
@[expose] def idBits4 (n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun i => (1 <<< i, 0)

/-- Two-plane rows of the product matrix. -/
@[expose] def foldBits4 (τ : Tag) (L : List (Fin τ.rank → ℤ))
    (ds : List ((Fin τ.rank → ℤ) × GF4)) : List (ℕ × ℕ) :=
  ds.foldr (fun p rows => stepBits4 τ L p.1 p.2 rows) (idBits4 L.length)

theorem idBits4_mat (n : ℕ) : toMat4 n (idBits4 n) = 1 := by
  ext i j
  simp only [toMat4, idBits4, Matrix.of_apply, Matrix.one_apply, gcode]
  have hi : i.val < n := i.isLt
  simp [List.getD_eq_getElem?_getD, hi, Nat.shiftLeft_eq, Nat.testBit_two_pow, Fin.ext_iff,
    eq_comm]

theorem layProdK_eq_toMat4 (L : List (Fin τ.rank → ℤ)) (ds : List ((Fin τ.rank → ℤ) × GF4)) :
    layProdK τ GF4 L ds = toMat4 L.length (foldBits4 τ L ds) := by
  induction ds with
  | nil => simp [layProdK, foldBits4, idBits4_mat]
  | cons p ds ih =>
    have : layProdK τ GF4 L (p :: ds) = layMatK τ GF4 L p.1 p.2 * layProdK τ GF4 L ds := by
      simp [layProdK, List.map_cons, List.prod_cons]
    rw [this, ih]
    exact (stepBits4_mat L p.1 p.2 (foldBits4 τ L ds)).symm

end CFSG.LeanEval.Ore.ExcResidue
