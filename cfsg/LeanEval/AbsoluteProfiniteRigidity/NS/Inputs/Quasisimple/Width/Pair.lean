module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SL

/-!
# The block-swap identity (node `w-pair`, W2)

For `X ∈ SL_ι(K)`: `diag(X, X⁻¹) = [diag(X, 1), σ]` in `SL_{ι ⊕ ι}(K)` with
`σ = [[0,-1],[1,0]]` (blocks `ι × ι`; `σ ∈ SL` for every `ι`, no parity condition).
Consequence: `diag(X, Y)` is a single commutator whenever `Y = Q X⁻¹ Q⁻¹` for some `Q ∈ GL_ι`.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- `[[1,c],[0,1]]` in `SL_{ι ⊕ ι}`. -/
@[expose] def blockUpper (c : Matrix ι ι K) : SpecialLinearGroup (ι ⊕ ι) K :=
  ⟨fromBlocks 1 c 0 1, by rw [det_fromBlocks_zero₂₁]; simp⟩

/-- `[[1,0],[c,1]]` in `SL_{ι ⊕ ι}`. -/
@[expose] def blockLower (c : Matrix ι ι K) : SpecialLinearGroup (ι ⊕ ι) K :=
  ⟨fromBlocks 1 0 c 1, by rw [det_fromBlocks_zero₁₂]; simp⟩

theorem blockLower_coe (c : Matrix ι ι K) :
    ((blockLower c : SpecialLinearGroup (ι ⊕ ι) K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K) = fromBlocks 1 0 c 1 := rfl

/-- The block swap `σ = [[0,-1],[1,0]]`. -/
@[expose] def swapSL : SpecialLinearGroup (ι ⊕ ι) K :=
  blockUpper (-1) * blockLower 1 * blockUpper (-1)

theorem swapSL_coe : ((swapSL : SpecialLinearGroup (ι ⊕ ι) K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K) =
    fromBlocks 0 (-1) 1 0 := by
  change fromBlocks (1 : Matrix ι ι K) (-1) 0 1 * fromBlocks 1 0 1 1 * fromBlocks 1 (-1) 0 1 = _
  simp [fromBlocks_multiply]

theorem swapSL_mul_diag2 (Y Z : SpecialLinearGroup ι K) :
    (swapSL : SpecialLinearGroup (ι ⊕ ι) K) * diag2 (Y, Z) = diag2 (Z, Y) * swapSL := by
  apply Subtype.ext
  change ((swapSL : SpecialLinearGroup (ι ⊕ ι) K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K) *
      fromBlocks (Y : Matrix ι ι K) 0 0 (Z : Matrix ι ι K) =
    fromBlocks (Z : Matrix ι ι K) 0 0 (Y : Matrix ι ι K) *
      ((swapSL : SpecialLinearGroup (ι ⊕ ι) K) : Matrix (ι ⊕ ι) (ι ⊕ ι) K)
  rw [swapSL_coe]
  simp [fromBlocks_multiply]

theorem swapSL_conj_diag2 (Y Z : SpecialLinearGroup ι K) :
    (swapSL : SpecialLinearGroup (ι ⊕ ι) K) * diag2 (Y, Z) * swapSL⁻¹ = diag2 (Z, Y) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact swapSL_mul_diag2 Y Z

/-- `diag(X, X⁻¹)` is a commutator (in `SL`). -/
theorem diag2_inv_eq_comm (X : SpecialLinearGroup ι K) :
    diag2 (X, X⁻¹) = diag2 (X, 1) * swapSL * (diag2 (X, 1))⁻¹ * swapSL⁻¹ := by
  have h : (swapSL : SpecialLinearGroup (ι ⊕ ι) K) * (diag2 (X, 1))⁻¹ * swapSL⁻¹ = diag2 (1, X⁻¹) := by
    have : (diag2 (X, 1) : SpecialLinearGroup (ι ⊕ ι) K)⁻¹ = diag2 (X⁻¹, 1) := by
      rw [← map_inv]; simp
    rw [this, swapSL_conj_diag2]
  calc diag2 (X, X⁻¹) = diag2 (X, 1) * diag2 (1, X⁻¹) := by rw [← map_mul]; simp
    _ = _ := by rw [← h]; simp only [mul_assoc]

theorem isCommProd_diag2_inv (X : SpecialLinearGroup ι K) :
    IsCommProd 1 (diag2 (X, X⁻¹) : SpecialLinearGroup (ι ⊕ ι) K) := by
  rw [diag2_inv_eq_comm]; exact isCommProd_one _ _

/-- `diag(1, Q) ∈ GL_{ι ⊕ ι}`. -/
@[expose] def unitDiag2 (Q : (Matrix ι ι K)ˣ) : (Matrix (ι ⊕ ι) (ι ⊕ ι) K)ˣ where
  val := fromBlocks 1 0 0 (Q : Matrix ι ι K)
  inv := fromBlocks 1 0 0 ((Q⁻¹ : (Matrix ι ι K)ˣ) : Matrix ι ι K)
  val_inv := by simp [fromBlocks_multiply, Units.mul_inv]
  inv_val := by simp [fromBlocks_multiply, Units.inv_mul]

theorem slConj_unitDiag2 (Q : (Matrix ι ι K)ˣ) (X Y : SpecialLinearGroup ι K) :
    slConj (unitDiag2 Q) (diag2 (X, Y) : SpecialLinearGroup (ι ⊕ ι) K) = diag2 (X, slConj Q Y) := by
  apply Subtype.ext
  change (fromBlocks 1 0 0 (Q : Matrix ι ι K)) * fromBlocks (X : Matrix ι ι K) 0 0 (Y : Matrix ι ι K) *
      fromBlocks 1 0 0 ((Q⁻¹ : (Matrix ι ι K)ˣ) : Matrix ι ι K) =
    fromBlocks (X : Matrix ι ι K) 0 0
      ((Q : Matrix ι ι K) * (Y : Matrix ι ι K) * ((Q⁻¹ : (Matrix ι ι K)ˣ) : Matrix ι ι K))
  simp [fromBlocks_multiply]

/-- `diag(X, Y)` is a commutator when `Y` is `GL`-conjugate to `X⁻¹`. -/
theorem isCommProd_diag2_of_conj (X Y : SpecialLinearGroup ι K) (Q : (Matrix ι ι K)ˣ)
    (h : slConj Q X⁻¹ = Y) : IsCommProd 1 (diag2 (X, Y) : SpecialLinearGroup (ι ⊕ ι) K) := by
  have := isCommProd_slConj (isCommProd_diag2_inv X) (unitDiag2 Q)
  rwa [slConj_unitDiag2, h] at this

end NikolovSegal.Quasisimple.Width
