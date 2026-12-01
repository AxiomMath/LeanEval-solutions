module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# `SL_ι(K)` infrastructure for the width arguments (node `w-sl`)

* `slConj P`: conjugation by an invertible matrix, an endomorphism of `SL`;
* `slReindex e`: `SL_ι ≃* SL_κ`;
* `diag2 X Y`: block-diagonal element of `SL_{ι ⊕ κ}`.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {K : Type*} [Field K]

theorem conj_mul_aux {M : Type*} [Monoid M] (p q a b : M) (h : q * p = 1) :
    p * (a * b) * q = (p * a * q) * (p * b * q) := by
  calc p * (a * b) * q = p * a * (q * p) * b * q := by rw [h]; simp [mul_assoc]
    _ = _ := by simp [mul_assoc]

/-- Conjugation by an invertible matrix, as an endomorphism of `SL`. -/
@[expose] def slConj (P : (Matrix ι ι K)ˣ) : SpecialLinearGroup ι K →* SpecialLinearGroup ι K where
  toFun g := ⟨(P : Matrix ι ι K) * g * ((P⁻¹ : (Matrix ι ι K)ˣ) : Matrix ι ι K), by
    rw [det_mul, det_mul, g.2, mul_one, ← det_mul, Units.mul_inv, det_one]⟩
  map_one' := by
    apply Subtype.ext
    simp [Units.mul_inv]
  map_mul' g h := by
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul]
    exact conj_mul_aux _ _ _ _ (Units.inv_mul P)

theorem slConj_coe (P : (Matrix ι ι K)ˣ) (g : SpecialLinearGroup ι K) :
    ((slConj P g : SpecialLinearGroup ι K) : Matrix ι ι K) =
      (P : Matrix ι ι K) * g * ((P⁻¹ : (Matrix ι ι K)ˣ) : Matrix ι ι K) := rfl

theorem isCommProd_slConj {δ : ℕ} {g : SpecialLinearGroup ι K} (hg : IsCommProd δ g)
    (P : (Matrix ι ι K)ˣ) : IsCommProd δ (slConj P g) :=
  hg.map (slConj P)

/-- Reindexing `SL_ι ≃* SL_κ`. -/
@[expose] def slReindex (e : ι ≃ κ) : SpecialLinearGroup ι K ≃* SpecialLinearGroup κ K where
  toFun g := ⟨Matrix.reindex e e (g : Matrix ι ι K), by rw [det_reindex_self]; exact g.2⟩
  invFun g := ⟨Matrix.reindex e.symm e.symm (g : Matrix κ κ K), by rw [det_reindex_self]; exact g.2⟩
  left_inv g := by apply Subtype.ext; simp
  right_inv g := by apply Subtype.ext; simp
  map_mul' g h := by
    apply Subtype.ext
    change Matrix.reindex e e ((g : Matrix ι ι K) * (h : Matrix ι ι K)) =
      Matrix.reindex e e (g : Matrix ι ι K) * Matrix.reindex e e (h : Matrix ι ι K)
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem slReindex_coe (e : ι ≃ κ) (g : SpecialLinearGroup ι K) :
    ((slReindex e g : SpecialLinearGroup κ K) : Matrix κ κ K) = Matrix.reindex e e (g : Matrix ι ι K) :=
  rfl

/-- Block-diagonal element of `SL_{ι ⊕ κ}`. -/
@[expose] def diag2 :
    SpecialLinearGroup ι K × SpecialLinearGroup κ K →* SpecialLinearGroup (ι ⊕ κ) K where
  toFun p := ⟨fromBlocks (p.1 : Matrix ι ι K) 0 0 (p.2 : Matrix κ κ K), by
    rw [det_fromBlocks_zero₂₁, p.1.2, p.2.2, mul_one]⟩
  map_one' := by
    apply Subtype.ext
    change fromBlocks (((1 : SpecialLinearGroup ι K) : Matrix ι ι K)) 0 0
      (((1 : SpecialLinearGroup κ K) : Matrix κ κ K)) = 1
    simp [fromBlocks_one]
  map_mul' p q := by
    apply Subtype.ext
    change fromBlocks ((p.1 * q.1 : SpecialLinearGroup ι K) : Matrix ι ι K) 0 0
      ((p.2 * q.2 : SpecialLinearGroup κ K) : Matrix κ κ K) =
      fromBlocks (p.1 : Matrix ι ι K) 0 0 (p.2 : Matrix κ κ K) *
      fromBlocks (q.1 : Matrix ι ι K) 0 0 (q.2 : Matrix κ κ K)
    simp [fromBlocks_multiply]

theorem diag2_coe (X : SpecialLinearGroup ι K) (Y : SpecialLinearGroup κ K) :
    ((diag2 (X, Y) : SpecialLinearGroup (ι ⊕ κ) K) : Matrix (ι ⊕ κ) (ι ⊕ κ) K) =
      fromBlocks (X : Matrix ι ι K) 0 0 (Y : Matrix κ κ K) := rfl

end NikolovSegal.Quasisimple.Width
