module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Gen

/-!
# `φ₆` of the elementary matrices, and the library `blockOp` (the `SU₆` embedding)

`N6 (1 + c E_{ij}) = 1 + c · Bint (E_{ij})`; for the simple pairs `(i, i±1)` the integer matrix
`Bint` is the permutation pattern of the simple root operator (checked by `decide +kernel`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley Matrix
open scoped MatrixGroups

variable {k : Type*} [Field k]

theorem N6_tv6 (i j : Fin 6) (h : i ≠ j) (c : k) :
    N6 k (tv6 i j h c) = 1 + c • (Bint (Eint i j)).map (Int.castRingHom k) := by
  unfold N6 blockM Bint
  rw [dualM_tv6, wedge_tv6]
  have : ∀ (A : Matrix (Fin 6) (Fin 6) ℤ) (B : Matrix (Fin 15) (Fin 15) ℤ),
      (Matrix.fromBlocks (1 + c • A.map (Int.castRingHom k)) 0 0
        (Matrix.fromBlocks (1 + c • B.map (Int.castRingHom k)) 0 0
          (1 + c • A.map (Int.castRingHom k)))) =
      1 + c • (Matrix.fromBlocks A 0 0 (Matrix.fromBlocks B 0 0 A)).map (Int.castRingHom k) := by
    intro A B
    ext x y
    rcases x with x | x | x <;> rcases y with y | y | y <;>
      simp [Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  rw [this]
  ext x y
  simp [Matrix.submatrix_apply, Matrix.one_apply, su6E.injective.eq_iff]

/-- Boolean check of the pattern of `Bint` for a pair `(a, b)` of distinct indices with the
weight value `w` at the node `n` -/
@[expose] def patChk (E : Matrix (Fin 6) (Fin 6) ℤ) (n : Fin (Tag.rank .E6)) (w : ℤ) : Bool :=
  (List.finRange e6Data.d).all fun x => (List.finRange e6Data.d).all fun y =>
    decide (Bint E x y = if e6Data.wt y n = w ∧ x = sR n y then 1 else 0)

theorem patChk_spec {E : Matrix (Fin 6) (Fin 6) ℤ} {n : Fin (Tag.rank .E6)} {w : ℤ}
    (h : patChk E n w = true) (x y : Fin e6Data.d) :
    Bint E x y = if e6Data.wt y n = w ∧ x = sR n y then 1 else 0 := by
  unfold patChk at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq] at h
  exact h x y

set_option maxRecDepth 100000 in
theorem upChk : ∀ i : Fin 5, patChk (Eint i.castSucc i.succ) (su6Node i) (-1) = true := by
  unfold patChk Bint Eint dD dW Dz su6Node su6E su6LabE su6Blk su6Lab sR; decide +kernel

set_option maxRecDepth 100000 in
theorem lowChk : ∀ i : Fin 5, patChk (Eint i.succ i.castSucc) (su6Node i) 1 = true := by
  unfold patChk Bint Eint dD dW Dz su6Node su6E su6LabE su6Blk su6Lab sR; decide +kernel

end CFSG.LeanEval.Ore.TwistedE6Core
