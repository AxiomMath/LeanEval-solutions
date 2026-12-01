module

public import LeanEval.Ore.Lie.ExcResidue.AdWord

/-!
# Bitmask evaluation of `layProd` (exceptional residue, T-act)

Rows of a matrix over `𝔽_2` are `Nat` bitmasks, so products are `xor`s, which the kernel
evaluates with GMP.  `layProd τ L ds = adBitMat n (foldBits τ L ds)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag}

/-- The bit `j` of `n`, as an element of `𝔽_2`. -/
@[expose] def bitZ (n j : ℕ) : ZMod 2 := if n.testBit j then 1 else 0

/-- Matrix from bitmask rows. -/
@[expose] def adBitMat (n : ℕ) (rows : List Nat) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => bitZ (rows.getD i 0) j

theorem bitZ_xor (a b j : ℕ) : bitZ (a ^^^ b) j = bitZ a j + bitZ b j := by
  unfold bitZ
  rw [Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> decide

theorem foldl_xor_bitZ (cond : ℕ → Prop) [DecidablePred cond] (r : ℕ → ℕ) (j : ℕ) :
    ∀ (N acc : ℕ), bitZ ((List.range N).foldl (fun a k => if cond k then a ^^^ r k else a) acc) j =
      bitZ acc j + ∑ k ∈ Finset.range N, if cond k then bitZ (r k) j else 0 := by
  intro N
  induction N with
  | zero => intro acc; simp
  | succ N ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ,
      ← add_assoc, ← ih]
    by_cases h : cond N
    · simp only [h, if_true, bitZ_xor]
    · simp [h]

/-- One multiplication step by `1 + shift_δ`, on bitmask rows. -/
@[expose] def stepBits (τ : Tag) (L : List (Fin τ.rank → ℤ)) (δ : Fin τ.rank → ℤ)
    (rows : List Nat) : List Nat :=
  (List.range L.length).map fun i =>
    (List.range L.length).foldl
      (fun a k => if δ + L.getD k 0 = L.getD i 0 then a ^^^ rows.getD k 0 else a) (rows.getD i 0)

theorem stepBits_bitMat (L : List (Fin τ.rank → ℤ)) (δ : Fin τ.rank → ℤ) (rows : List Nat) :
    adBitMat L.length (stepBits τ L δ rows) = layMat τ L δ * adBitMat L.length rows := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  have hi : i.val < L.length := i.isLt
  have e1 : (stepBits τ L δ rows).getD i 0 =
      (List.range L.length).foldl
        (fun a k => if δ + L.getD k 0 = L.getD i 0 then a ^^^ rows.getD k 0 else a)
        (rows.getD i 0) := by
    simp [stepBits, List.getD_eq_getElem?_getD, hi]
  simp only [adBitMat, Matrix.of_apply, e1]
  rw [foldl_xor_bitZ (fun k => δ + L.getD k 0 = L.getD i 0) (fun k => rows.getD k 0) j]
  simp only [layMat, Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun k => if δ + L.getD k 0 = L.getD i 0 then
    bitZ (rows.getD k 0) j else 0) L.length]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : L.getD k.val 0 = L.get k := by simp [List.getD_eq_getElem?_getD]
  have hi' : L.getD i.val 0 = L.get i := by simp [List.getD_eq_getElem?_getD]
  rw [hk, hi']
  by_cases h : L.get i = δ + L.get k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun e => h e.symm), if_neg h]

/-- Identity matrix rows. -/
@[expose] def idBits (n : ℕ) : List Nat := (List.range n).map fun i => 1 <<< i

/-- Bitmask rows of the product matrix. -/
@[expose] def foldBits (τ : Tag) (L : List (Fin τ.rank → ℤ)) (ds : List (Fin τ.rank → ℤ)) :
    List Nat := ds.foldr (fun δ rows => stepBits τ L δ rows) (idBits L.length)

theorem idBits_bitMat (n : ℕ) : adBitMat n (idBits n) = 1 := by
  ext i j
  simp only [adBitMat, idBits, Matrix.of_apply, Matrix.one_apply, bitZ]
  have hi : i.val < n := i.isLt
  simp [List.getD_eq_getElem?_getD, hi, Nat.shiftLeft_eq, Nat.testBit_two_pow, Fin.ext_iff,
    eq_comm]

theorem layProd_eq_bitMat (L : List (Fin τ.rank → ℤ)) (ds : List (Fin τ.rank → ℤ)) :
    layProd τ L ds = adBitMat L.length (foldBits τ L ds) := by
  induction ds with
  | nil => simp [layProd, foldBits, idBits_bitMat]
  | cons δ ds ih =>
    have : layProd τ L (δ :: ds) = layMat τ L δ * layProd τ L ds := by
      simp [layProd, List.map_cons, List.prod_cons]
    rw [this, ih]
    exact (stepBits_bitMat L δ (foldBits τ L ds)).symm

end CFSG.LeanEval.Ore.ExcResidue
