module

public import LeanEval.Ore.Lie.PSp.Gauss
public import LeanEval.Ore.Lie.PSp.SiegelBigCell
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Borel → Siegel extraction for `Sp_{2n}(K)`

From `sp_gauss`: `k g k⁻¹ = x z` with `x` lower, `z` upper unitriangular symplectic; then
`x z = low(C) · Lev(L·U) · up(B)` with `C, B` symmetric, `L` lower and `U` upper unitriangular.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- block shape of a lower unitriangular symplectic matrix -/
lemma lo_blocks {x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hx : IsLoUni x) :
    x.toBlocks₁₂ = 0 ∧ x.toBlocks₁₁.BlockTriangular OrderDual.toDual ∧ (∀ i, x.toBlocks₁₁ i i = 1) := by
  refine ⟨?_, ?_, fun i => hx.2 _⟩
  · ext i j
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply]
    apply hx.1
    simp only [pos, Sum.elim_inl, Sum.elim_inr]
    have := i.2; have := j.2; omega
  · intro i j hij
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply]
    apply hx.1
    simp only [pos, Sum.elim_inl]
    simpa using hij

lemma up_blocks {x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hx : IsUpUni x) :
    x.toBlocks₂₁ = 0 ∧ x.toBlocks₁₁.BlockTriangular id ∧ (∀ i, x.toBlocks₁₁ i i = 1) := by
  refine ⟨?_, ?_, fun i => hx.2 _⟩
  · ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply]
    apply hx.1
    simp only [pos, Sum.elim_inl, Sum.elim_inr]
    have := i.2; have := j.2; omega
  · intro i j hij
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply]
    apply hx.1
    simp only [pos, Sum.elim_inl]
    simpa using hij


lemma det_one_of_lo {A : Matrix (Fin n) (Fin n) K} (h : A.BlockTriangular OrderDual.toDual)
    (hd : ∀ i, A i i = 1) : A.det = 1 := by
  rw [Matrix.det_of_lowerTriangular A h]; simp [hd]

lemma det_one_of_up {A : Matrix (Fin n) (Fin n) K} (h : A.BlockTriangular id)
    (hd : ∀ i, A i i = 1) : A.det = 1 := by
  rw [Matrix.det_of_upperTriangular h]; simp [hd]

/-- Gram relations for a lower block triangular symplectic matrix. -/
lemma lo_sp {A1 C1 D1 : Matrix (Fin n) (Fin n) K}
    (h : IsSp (fromBlocks A1 0 C1 D1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) :
    A1ᵀ * D1 = 1 ∧ A1ᵀ * C1 = C1ᵀ * A1 := by
  unfold IsSp Jm at h
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
    zero_add, add_zero] at h
  have h' := Matrix.fromBlocks_inj.1 h
  refine ⟨by simpa using h'.2.1, ?_⟩
  have := h'.1
  exact (neg_add_eq_zero.1 this).symm

lemma up_sp {A2 B2 D2 : Matrix (Fin n) (Fin n) K}
    (h : IsSp (fromBlocks A2 B2 0 D2 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)) :
    A2ᵀ * D2 = 1 ∧ B2ᵀ * D2 = D2ᵀ * B2 := by
  unfold IsSp Jm at h
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
    zero_add, add_zero] at h
  have h' := Matrix.fromBlocks_inj.1 h
  refine ⟨by simpa using h'.2.1, ?_⟩
  have := h'.2.2.2
  exact (neg_add_eq_zero.1 this).symm


lemma siegel_of_lo_up {x z : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K} (hx : IsSp x) (hz : IsSp z)
    (hxl : IsLoUni x) (hzu : IsUpUni z) :
    ∃ (C B L U : Matrix (Fin n) (Fin n) K), Cᵀ = C ∧ Bᵀ = B ∧
      L.BlockTriangular OrderDual.toDual ∧ (∀ i, L i i = 1) ∧ U.BlockTriangular id ∧
      (∀ i, U i i = 1) ∧
      x * z = spLow C * fromBlocks (L * U) 0 0 ((L * U)⁻¹)ᵀ * spUp B := by
  obtain ⟨h12, hLt, hLd⟩ := lo_blocks hxl
  obtain ⟨h21, hUt, hUd⟩ := up_blocks hzu
  set A1 := x.toBlocks₁₁ with hA1
  set C1 := x.toBlocks₂₁ with hC1
  set D1 := x.toBlocks₂₂ with hD1
  set A2 := z.toBlocks₁₁ with hA2
  set B2 := z.toBlocks₁₂ with hB2
  set D2 := z.toBlocks₂₂ with hD2
  have hxe : x = fromBlocks A1 0 C1 D1 := by
    rw [← h12]; exact (fromBlocks_toBlocks x).symm
  have hze : z = fromBlocks A2 B2 0 D2 := by
    rw [← h21]; exact (fromBlocks_toBlocks z).symm
  rw [hxe] at hx
  rw [hze] at hz
  obtain ⟨hAD1, hAC1⟩ := lo_sp hx
  obtain ⟨hAD2, hBD2⟩ := up_sp hz
  have d1 : A1.det = 1 := det_one_of_lo hLt hLd
  have d2 : A2.det = 1 := det_one_of_up hUt hUd
  have u1 : IsUnit A1.det := by rw [d1]; exact isUnit_one
  have u2 : IsUnit A2.det := by rw [d2]; exact isUnit_one
  have i1 : A1 * A1⁻¹ = 1 := Matrix.mul_nonsing_inv _ u1
  have i1' : A1⁻¹ * A1 = 1 := Matrix.nonsing_inv_mul _ u1
  have i2 : A2 * A2⁻¹ = 1 := Matrix.mul_nonsing_inv _ u2
  have i2' : A2⁻¹ * A2 = 1 := Matrix.nonsing_inv_mul _ u2
  have t1 : (A1⁻¹)ᵀ * A1ᵀ = 1 := by rw [← Matrix.transpose_mul, i1, Matrix.transpose_one]
  have t2 : (A2⁻¹)ᵀ * A2ᵀ = 1 := by rw [← Matrix.transpose_mul, i2, Matrix.transpose_one]
  have t2' : A2ᵀ * (A2⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, i2', Matrix.transpose_one]
  have e1 : D1 = (A1⁻¹)ᵀ := by
    calc D1 = ((A1⁻¹)ᵀ * A1ᵀ) * D1 := by rw [t1, one_mul]
      _ = (A1⁻¹)ᵀ := by rw [Matrix.mul_assoc, hAD1, mul_one]
  have e2 : D2 = (A2⁻¹)ᵀ := by
    calc D2 = ((A2⁻¹)ᵀ * A2ᵀ) * D2 := by rw [t2, one_mul]
      _ = (A2⁻¹)ᵀ := by rw [Matrix.mul_assoc, hAD2, mul_one]
  refine ⟨C1 * A1⁻¹, A2⁻¹ * B2, A1, A2, ?_, ?_, hLt, hLd, hUt, hUd, ?_⟩
  · have : C1ᵀ = A1ᵀ * C1 * A1⁻¹ := by
      calc C1ᵀ = C1ᵀ * (A1 * A1⁻¹) := by rw [i1, mul_one]
        _ = (C1ᵀ * A1) * A1⁻¹ := by rw [Matrix.mul_assoc]
        _ = _ := by rw [← hAC1]
    rw [Matrix.transpose_mul, this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, t1, one_mul]
  · have := hBD2
    rw [e2, Matrix.transpose_transpose] at this
    rw [Matrix.transpose_mul]
    exact this
  · rw [hxe, hze]
    simp only [spLow, spUp, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.mul_inv_rev, Matrix.transpose_mul]
    congr 1
    · rw [Matrix.mul_assoc A1 A2, ← Matrix.mul_assoc A2, i2, one_mul]
    · rw [Matrix.mul_assoc C1, ← Matrix.mul_assoc A1⁻¹, i1', one_mul]
    · rw [e1, e2]
      congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A2, i2, one_mul, ← Matrix.mul_assoc A1⁻¹, i1', one_mul]

/-- **Borel → Siegel extraction.**  Every non-`-1` element of `Sp_{2n}(K)` is conjugate to
`low(C)·Lev(A)·up(B)` with `C, B` symmetric and `A = L·U` (lower × upper unitriangular, so `det A = 1`). -/
theorem sp_siegel_extract (n : ℕ) (K : Type) [Field K] [Finite K] (g : StatedSp n K)
    (hg : (((g : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) ≠ -1) :
    ∃ (k : StatedSp n K) (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
      (L U : Matrix (Fin n) (Fin n) K), Cᵀ = C ∧ Bᵀ = B ∧
      L.BlockTriangular OrderDual.toDual ∧ (∀ i, L i i = 1) ∧ U.BlockTriangular id ∧
      (∀ i, U i i = 1) ∧ (A : Matrix (Fin n) (Fin n) K) = L * U ∧
      (A : Matrix (Fin n) (Fin n) K).det = 1 ∧
      ((((k * g * k⁻¹ : StatedSp n K)) : GL (Fin n ⊕ Fin n) K) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev A * spUp B := by
  obtain ⟨k, x, z, hx, hz, e⟩ := sp_gauss n K g hg
  obtain ⟨C, B, L, U, hC, hB, hLt, hLd, hUt, hUd, hxz⟩ :=
    siegel_of_lo_up (isSp_of_mem x) (isSp_of_mem z) hx hz
  have dL : L.det = 1 := det_one_of_lo hLt hLd
  have dU : U.det = 1 := det_one_of_up hUt hUd
  have dA : (L * U).det = 1 := by rw [Matrix.det_mul, dL, dU, one_mul]
  have hu : IsUnit (L * U).det := by rw [dA]; exact isUnit_one
  refine ⟨k, C, B, Matrix.GeneralLinearGroup.mkOfDetNeZero (L * U) (by rw [dA]; exact one_ne_zero),
    L, U, hC, hB, hLt, hLd, hUt, hUd, rfl, dA, ?_⟩
  rw [e]
  have h1 : ((x * z : StatedSp n K) : GL (Fin n ⊕ Fin n) K) =
      (x : GL (Fin n ⊕ Fin n) K) * (z : GL (Fin n ⊕ Fin n) K) := rfl
  rw [h1, Units.val_mul, hxz]
  congr 2
  unfold spLev
  have : (((Matrix.GeneralLinearGroup.mkOfDetNeZero (L * U) (by rw [dA]; exact one_ne_zero))⁻¹ :
      GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (L * U)⁻¹ := by
    symm; apply Matrix.inv_eq_right_inv
    have := Units.mul_inv (Matrix.GeneralLinearGroup.mkOfDetNeZero (L * U) (by rw [dA]; exact one_ne_zero))
    exact this

  rw [this]; rfl

end CFSG.LeanEval.Ore
