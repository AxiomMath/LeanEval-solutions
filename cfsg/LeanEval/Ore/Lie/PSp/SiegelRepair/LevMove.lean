module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Dec

/-!
# The combined move `low(C₀)·up(B₀)` on a Levi element
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- `diag(A, A⁻ᵀ)` for a matrix `A` -/
@[expose] noncomputable def levM (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := fromBlocks A 0 0 (A⁻¹)ᵀ

lemma levM_one : levM (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  simp [levM, Matrix.fromBlocks_one]

lemma levM_mul (X Y : Matrix (Fin n) (Fin n) K) :
    levM X * levM Y = levM (X * Y) := by
  simp only [levM, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_inv_rev, Matrix.transpose_mul]

lemma isSp_levM {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A.det) : IsSp (levM A) := by
  have i1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hA
  have i2 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hA
  have t1 : A⁻¹ᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, i2, Matrix.transpose_one]
  have t2 : Aᵀ * A⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, i1, Matrix.transpose_one]
  simp [IsSp, levM, Jm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, t1, t2, i1, i2]

lemma move_block (A B0 C0 : Matrix (Fin n) (Fin n) K) :
    (spLow C0 * spUp B0 * levM A * spUp (-B0) * spLow (-C0)).toBlocks₁₁ =
      A - (B0 * (A⁻¹)ᵀ - A * B0) * C0 := by
  simp only [spLow, spUp, levM, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc]
  abel

lemma isSp_spLow' {C : Matrix (Fin n) (Fin n) K} (h : Cᵀ = C) : IsSp (spLow C) := isSp_uL h
lemma isSp_spUp' {C : Matrix (Fin n) (Fin n) K} (h : Cᵀ = C) : IsSp (spUp C) := isSp_uU h

lemma spLow_mul_neg (C : Matrix (Fin n) (Fin n) K) : spLow C * spLow (-C) = 1 := by
  simp [spLow, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

lemma spUp_mul_neg (C : Matrix (Fin n) (Fin n) K) : spUp C * spUp (-C) = 1 := by
  simp [spUp, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- the combined move: conjugate `Lev(A)` (already `Lev(Q)`-conjugated to `Lev(Anf)`) by `low(C₀)·up(B₀)`. -/
lemma move_main {A Anf Q Q' B0 C0 P : Matrix (Fin n) (Fin n) K}
    (hQ : Q * Q' = 1) (hQ' : Q' * Q = 1) (hAnf : Q * A * Q' = Anf) (hAnfu : IsUnit Anf.det)
    (hB0 : B0ᵀ = B0) (hC0 : C0ᵀ = C0)
    (hP : Anf - (B0 * (Anf⁻¹)ᵀ - Anf * B0) * C0 = P) (hPu : IsUnit P.det)
    (g : GL (Fin n ⊕ Fin n) K) (k0 : StatedSp n K)
    (hk0 : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = levM A) :
    ∃ k : StatedSp n K, ∃ C B : Matrix (Fin n) (Fin n) K, Cᵀ = C ∧ Bᵀ = B ∧
      ((((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
        spLow C * fromBlocks P 0 0 (P⁻¹)ᵀ * spUp B := by
  have hQu : IsUnit Q.det := Matrix.isUnit_det_of_right_inverse hQ
  have hQ'u : IsUnit Q'.det := Matrix.isUnit_det_of_right_inverse hQ'
  have lq : levM Q * levM Q' = 1 := by rw [levM_mul, hQ, levM_one]
  have lq' : levM Q' * levM Q = 1 := by rw [levM_mul, hQ', levM_one]
  have sa := isSp_spLow' hC0
  have sb := isSp_spUp' hB0
  have sb' := isSp_spUp' (C := -B0) (by rw [Matrix.transpose_neg, hB0])
  have sa' := isSp_spLow' (C := -C0) (by rw [Matrix.transpose_neg, hC0])
  have sq := isSp_levM hQu
  have sq' := isSp_levM hQ'u
  set a := spGL _ sa
  set b := spGL _ sb
  set c := spGL _ sq
  have ha : a⁻¹ = spGL _ sa' := spGL_inv sa sa' (spLow_mul_neg C0)
  have hb : b⁻¹ = spGL _ sb' := spGL_inv sb sb' (spUp_mul_neg B0)
  have hc : c⁻¹ = spGL _ sq' := spGL_inv sq sq' lq
  refine ⟨a * b * c * k0, ?_⟩
  set M := spLow C0 * spUp B0 * levM Anf * spUp (-B0) * spLow (-C0) with hM
  have hMeq : ((((a * b * c * k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((a * b * c * k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = M := by
    have key : (((a * b * c * k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((a * b * c * k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) =
        (((a : GL (Fin n ⊕ Fin n) K) * (b : GL (Fin n ⊕ Fin n) K) * (c : GL (Fin n ⊕ Fin n) K)) *
          (((k0 : GL (Fin n ⊕ Fin n) K)) * g * ((k0 : GL (Fin n ⊕ Fin n) K))⁻¹) *
          ((((c⁻¹ : StatedSp n K)) : GL (Fin n ⊕ Fin n) K) * (((b⁻¹ : StatedSp n K)) : GL (Fin n ⊕ Fin n) K) *
            (((a⁻¹ : StatedSp n K)) : GL (Fin n ⊕ Fin n) K))) := by
      simp [mul_assoc]
    rw [key]
    simp only [Units.val_mul, hk0, ha, hb, hc, spGL_coe, Subgroup.coe_mul]
    have : levM Q * levM A * levM Q' = levM Anf := by rw [levM_mul, levM_mul, hAnf]
    have ea : (((a : StatedSp n K) : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K) = spLow C0 := rfl
    have eb : (((b : StatedSp n K) : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K) = spUp B0 := rfl
    have ec : (((c : StatedSp n K) : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K) = levM Q := rfl
    rw [hM, ea, eb, ec]
    simp only [Matrix.mul_assoc] at this ⊢
    rw [← this]; simp only [Matrix.mul_assoc]
  have hMsp : IsSp M := ((((sa.mul sb).mul (isSp_levM hAnfu)).mul sb').mul sa')
  have hM11 : M.toBlocks₁₁ = P := by rw [hM, move_block, ← hP]
  obtain ⟨C, B, hC, hB, hMd⟩ := siegel_dec hMsp (by rw [hM11]; exact hPu)
  rw [hM11] at hMd
  exact ⟨C, B, hC, hB, hMeq.trans hMd⟩

end CFSG.LeanEval.Ore
