module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegAux
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Cases
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Finish

/-!
# Levi conjugation of a Siegel cell `low(C) Lev(A) up(B)`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

namespace CNeg3

variable {n : ℕ} {K : Type} [Field K]

lemma conj_blocks {R X C B : Matrix (Fin n) (Fin n) K} (i1 : R⁻¹ * R = 1) (i2 : R * R⁻¹ = 1)
    (hX1 : X * X⁻¹ = 1) :
    fromBlocks R⁻¹ 0 0 Rᵀ * (spLow C * fromBlocks X 0 0 (X⁻¹)ᵀ * spUp B) *
        fromBlocks R 0 0 (R⁻¹)ᵀ =
      spLow (Rᵀ * C * R) * fromBlocks (R⁻¹ * X * R) 0 0 ((R⁻¹ * X⁻¹ * R)ᵀ) *
        spUp (R⁻¹ * B * (R⁻¹)ᵀ) := by
  have c1 : ∀ M : Matrix (Fin n) (Fin n) K, R * (R⁻¹ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, i2, Matrix.one_mul]
  have c2 : ∀ M : Matrix (Fin n) (Fin n) K, R⁻¹ * (R * M) = M := fun M => by
    rw [← Matrix.mul_assoc, i1, Matrix.one_mul]
  simp only [spLow, spUp, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.transpose_mul]
  refine Matrix.fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.mul_assoc, c1, c2]
  · simp [Matrix.mul_assoc, c1, c2]
  · simp [Matrix.mul_assoc, c1, c2]
  · simp [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, c1, c2]

lemma lev_conj_A [Finite K] (R : Matrix (Fin n) (Fin n) K) (hR : IsUnit R.det)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
    (g : GL (Fin n ⊕ Fin n) K) (k0 : StatedSp n K)
    (hk : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev A * spUp B) :
    ∃ (k1 : StatedSp n K) (A1 : GL (Fin n) K),
      (A1 : Matrix (Fin n) (Fin n) K) = R⁻¹ * (A : Matrix (Fin n) (Fin n) K) * R ∧
      ((((k1 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k1 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) =
      spLow (Rᵀ * C * R) * spLev A1 * spUp (R⁻¹ * B * (R⁻¹)ᵀ) := by
  have i1 : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hR
  have i2 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR
  have hRi : IsUnit R⁻¹.det := Matrix.isUnit_det_of_right_inverse i1
  have hii : R⁻¹⁻¹ = R := Matrix.nonsing_inv_nonsing_inv _ hR
  have hXu : IsUnit (A : Matrix (Fin n) (Fin n) K).det := Matrix.isUnits_det_units A
  have hX1 : (A : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hXu
  have hdetA1 : (R⁻¹ * (A : Matrix (Fin n) (Fin n) K) * R).det ≠ 0 := by
    rw [det_conj i1]; exact hXu.ne_zero
  let A1 : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdetA1
  have hA1 : (A1 : Matrix (Fin n) (Fin n) K) = R⁻¹ * (A : Matrix (Fin n) (Fin n) K) * R := rfl
  have hA1i : ((A1 : Matrix (Fin n) (Fin n) K))⁻¹ = R⁻¹ * (A : Matrix (Fin n) (Fin n) K)⁻¹ * R := by
    apply Matrix.inv_eq_right_inv
    rw [hA1]
    calc R⁻¹ * (A : Matrix (Fin n) (Fin n) K) * R * (R⁻¹ * (A : Matrix (Fin n) (Fin n) K)⁻¹ * R)
        = R⁻¹ * ((A : Matrix (Fin n) (Fin n) K) * (R * (R⁻¹ * ((A : Matrix (Fin n) (Fin n) K)⁻¹ * R)))) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          have c1 : ∀ M : Matrix (Fin n) (Fin n) K, R * (R⁻¹ * M) = M := fun M => by
            rw [← Matrix.mul_assoc, i2, Matrix.one_mul]
          rw [c1, ← Matrix.mul_assoc (A : Matrix (Fin n) (Fin n) K), hX1, Matrix.one_mul, i1]
  have sq := isSp_levM hRi
  have sq' := isSp_levM hR
  have lq : levM R⁻¹ * levM R = 1 := by rw [levM_mul, i1, levM_one]
  set c := spGL _ sq
  have hc : c⁻¹ = spGL _ sq' := spGL_inv sq sq' lq
  refine ⟨c * k0, A1, hA1, ?_⟩
  have key : (((c * k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((c * k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) =
      ((c : GL (Fin n ⊕ Fin n) K) * (((k0 : GL (Fin n ⊕ Fin n) K)) * g *
        ((k0 : GL (Fin n ⊕ Fin n) K))⁻¹) * (((c⁻¹ : StatedSp n K)) : GL (Fin n ⊕ Fin n) K)) := by
    simp [mul_assoc]
  rw [key]
  simp only [Units.val_mul, hk, hc, spGL_coe, Subgroup.coe_mul]
  have ec : (((c : StatedSp n K) : GL (Fin n ⊕ Fin n) K) : Matrix _ _ K) = levM R⁻¹ := rfl
  rw [ec]
  have eA : spLev A = fromBlocks (A : Matrix (Fin n) (Fin n) K) 0 0
      (((A : Matrix (Fin n) (Fin n) K))⁻¹)ᵀ := by
    unfold spLev; rw [spLev_inv_coe]
  have eA1 : spLev A1 = fromBlocks (R⁻¹ * (A : Matrix (Fin n) (Fin n) K) * R) 0 0
      ((R⁻¹ * (A : Matrix (Fin n) (Fin n) K)⁻¹ * R)ᵀ) := by
    unfold spLev; rw [spLev_inv_coe, hA1i, hA1]
  rw [eA, eA1]
  have := conj_blocks (C := C) (B := B) (X := (A : Matrix (Fin n) (Fin n) K)) i1 i2 hX1
  simp only [levM, hii]
  exact this

end CNeg3

end CFSG.LeanEval.Ore
