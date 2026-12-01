module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelMem

/-!
# SU₆ Siegel cell: the big cell `A = lowerG S₁ · levG (blkA A) · upperG S₂` (S1)
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] (σ : K →+* K)

/-- the two block identities of a unitary matrix -/
theorem un_blocks {A : Matrix (Fin 6) (Fin 6) K}
    (h : adjN σ A * Jn 6 * A = Jn 6) :
    adjN σ (blkC A) * J3 * blkA A + adjN σ (blkA A) * J3 * blkC A = 0 ∧
    adjN σ (blkC A) * J3 * blkB A + adjN σ (blkA A) * J3 * blkD A = J3 ∧
    adjN σ (blkD A) * J3 * blkB A + adjN σ (blkB A) * J3 * blkD A = 0 := by
  have hA := blocks6_eta A
  rw [← hA, adjN_blocks6, Jn6_eq, blocks6_mul, blocks6_mul] at h
  have e1 := congrArg blkA h
  have e2 := congrArg blkB h
  have e4 := congrArg blkD h
  simp only [blkA_blocks6, blkB_blocks6, blkC_blocks6, blkD_blocks6] at e1 e2 e4
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using e1
  · simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using e2
  · simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using e4

/-- the dual block identity `A J A^* = J` -/
theorem un_blocks' {A : Matrix (Fin 6) (Fin 6) K}
    (h : A * Jn 6 * adjN σ A = Jn 6) :
    blkB A * J3 * adjN σ (blkA A) + blkA A * J3 * adjN σ (blkB A) = 0 := by
  have hA := blocks6_eta A
  rw [← hA, adjN_blocks6, Jn6_eq, blocks6_mul, blocks6_mul] at h
  have e1 := congrArg blkA h
  simp only [blkA_blocks6, blkB_blocks6, blkC_blocks6, blkD_blocks6] at e1
  simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using e1

theorem un_dual {A : Matrix (Fin 6) (Fin 6) K} (h : adjN σ A * Jn 6 * A = Jn 6) :
    A * Jn 6 * adjN σ A = Jn 6 := by
  have hJ : (Jn 6 : Matrix (Fin 6) (Fin 6) K) * Jn 6 = 1 := Jn_mul_self
  have hl : (Jn 6 * adjN σ A * Jn 6) * A = 1 := by
    calc _ = Jn 6 * (adjN σ A * Jn 6 * A) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, hJ]
  have hr : A * (Jn 6 * adjN σ A * Jn 6) = 1 := mul_eq_one_comm.2 hl
  calc A * Jn 6 * adjN σ A = (A * (Jn 6 * adjN σ A * Jn 6)) * Jn 6 := by
        simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]
    _ = Jn 6 := by rw [hr, Matrix.one_mul]

theorem eq_of_add_eq_zero_mat {n : ℕ} {X Y : Matrix (Fin n) (Fin n) K} (h : X + Y = 0) : X = Y := by
  calc X = X + (Y + Y) := by rw [mat_add_self, add_zero]
    _ = (X + Y) + Y := by rw [add_assoc]
    _ = Y := by rw [h, zero_add]

section Algebra

variable {σ}

theorem cell_algebra (a b c d ai : Matrix (Fin 3) (Fin 3) K)
    (hai1 : a * ai = 1) (hai2 : ai * a = 1)
    (F1 : adjN σ c * J3 * a + adjN σ a * J3 * c = 0)
    (F2 : adjN σ c * J3 * b + adjN σ a * J3 * d = J3)
    (F1' : b * J3 * adjN σ a + a * J3 * adjN σ b = 0) :
    HermM σ (J3 * c * ai) ∧ HermM σ (J3 * ai * b) ∧ b = a * (J3 * (J3 * ai * b)) ∧
      c = J3 * (J3 * c * ai) * a ∧
      d = J3 * (J3 * c * ai) * a * (J3 * (J3 * ai * b)) + J3 * adjN σ ai * J3 := by
  have hJ := J3_mul_self (K := K)
  have g1 : adjN σ a * adjN σ ai = 1 := by rw [← adjN_mul, hai2, adjN_one]
  have g2 : adjN σ ai * adjN σ a = 1 := by rw [← adjN_mul, hai1, adjN_one]
  have f1 := eq_of_add_eq_zero_mat F1
  have f1' := eq_of_add_eq_zero_mat F1'
  have h1 : HermM σ (J3 * c * ai) := by
    unfold HermM
    rw [adjN_mul, adjN_mul, adjN_J3]
    calc adjN σ ai * (adjN σ c * J3) = adjN σ ai * (adjN σ c * J3 * (a * ai)) := by
          rw [hai1, Matrix.mul_one]
      _ = adjN σ ai * (adjN σ c * J3 * a) * ai := by simp only [Matrix.mul_assoc]
      _ = adjN σ ai * (adjN σ a * J3 * c) * ai := by rw [f1]
      _ = (adjN σ ai * adjN σ a) * J3 * c * ai := by simp only [Matrix.mul_assoc]
      _ = J3 * c * ai := by rw [g2, Matrix.one_mul]
  have h2 : HermM σ (J3 * ai * b) := by
    unfold HermM
    rw [adjN_mul, adjN_mul, adjN_J3]
    -- ai * b * J3 = J3 * adjN b * adjN ai
    have k : ai * b * J3 = J3 * adjN σ b * adjN σ ai := by
      calc ai * b * J3 = ai * (b * J3 * adjN σ a) * adjN σ ai := by
            simp only [Matrix.mul_assoc]; rw [g1, Matrix.mul_one]
        _ = ai * (a * J3 * adjN σ b) * adjN σ ai := by rw [f1']
        _ = J3 * adjN σ b * adjN σ ai := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc ai a, hai2, Matrix.one_mul]
    calc adjN σ b * (adjN σ ai * J3) = J3 * (J3 * adjN σ b * adjN σ ai) * J3 := by
          simp only [Matrix.mul_assoc, J3_mul_J3_mul]
      _ = J3 * (ai * b * J3) * J3 := by rw [k]
      _ = J3 * ai * b := by simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]
  have T : J3 * (J3 * c * ai) * a * (J3 * (J3 * ai * b)) = c * ai * b := by
    simp only [Matrix.mul_assoc, J3_mul_J3_mul]
    have : ai * (a * (ai * b)) = ai * b := by rw [← Matrix.mul_assoc ai a, hai2, Matrix.one_mul]
    rw [this]
  have hd : c * ai * b + d = J3 * adjN σ ai * J3 := by
    have e := congrArg (fun X => J3 * adjN σ ai * X) F2
    simp only [Matrix.mul_add] at e
    have e1 : J3 * adjN σ ai * (adjN σ c * J3 * b) = c * ai * b := by
      have : adjN σ ai * adjN σ c * J3 = J3 * c * ai := by
        have := h1; unfold HermM at this; rw [adjN_mul, adjN_mul, adjN_J3] at this; simpa only [Matrix.mul_assoc] using this
      calc J3 * adjN σ ai * (adjN σ c * J3 * b) = J3 * (adjN σ ai * adjN σ c * J3) * b := by
            simp only [Matrix.mul_assoc]
        _ = c * ai * b := by rw [this]; simp only [Matrix.mul_assoc, J3_mul_J3_mul]
    have e2 : J3 * adjN σ ai * (adjN σ a * J3 * d) = d := by
      calc _ = J3 * (adjN σ ai * adjN σ a) * J3 * d := by simp only [Matrix.mul_assoc]
        _ = d := by rw [g2]; simp only [Matrix.mul_one, hJ, Matrix.one_mul]
    rw [e1, e2] at e
    exact e
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_assoc, J3_mul_J3_mul]
    rw [← Matrix.mul_assoc a ai, hai1, Matrix.one_mul]
  · simp only [Matrix.mul_assoc, J3_mul_J3_mul, hai2, Matrix.mul_one]
  · rw [T]
    calc d = d + (c * ai * b + c * ai * b) := by rw [mat_add_self, add_zero]
      _ = (c * ai * b + d) + c * ai * b := by abel
      _ = _ := by rw [hd]; abel

end Algebra

/-- **Big cell.** A unitary matrix with invertible `A`-block is `lowerG S₁ · levG (blkA) · upperG S₂`. -/
theorem cell_of_blockinv {A : GL (Fin 6) K} (hA : A ∈ Un σ 6)
    (ha : IsUnit (blkA (A : Matrix (Fin 6) (Fin 6) K))) :
    ∃ (S₁ S₂ : Matrix (Fin 3) (Fin 3) K) (_ : HermM σ S₁) (_ : HermM σ S₂),
      A = lowerG S₁ * levG σ (ha.unit : GL (Fin 3) K) * upperG S₂ ∧
      blkC (A : Matrix (Fin 6) (Fin 6) K) = J3 * S₁ * blkA (A : Matrix (Fin 6) (Fin 6) K) ∧
      blkB (A : Matrix (Fin 6) (Fin 6) K) = blkA (A : Matrix (Fin 6) (Fin 6) K) * (J3 * S₂) := by
  set X : Matrix (Fin 6) (Fin 6) K := (A : Matrix (Fin 6) (Fin 6) K) with hX
  have hU : adjN σ X * Jn 6 * X = Jn 6 := hA
  obtain ⟨F1, F2, -⟩ := un_blocks σ hU
  have F1' := un_blocks' σ (un_dual σ hU)
  set u : GL (Fin 3) K := ha.unit with hu
  have hua : (u : Matrix (Fin 3) (Fin 3) K) = blkA X := ha.unit_spec
  have hai1 : blkA X * ((u⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = 1 := by
    rw [← hua, ← Units.val_mul]; simp
  have hai2 : ((u⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * blkA X = 1 := by
    rw [← hua, ← Units.val_mul]; simp
  obtain ⟨h1, h2, eB, eC, eD⟩ := cell_algebra (σ := σ) (blkA X) (blkB X) (blkC X) (blkD X)
    ((u⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) hai1 hai2 F1 F2 F1'
  refine ⟨_, _, h1, h2, ?_, ?_, ?_⟩
  rotate_left
  · rw [← hX]; simpa only [Matrix.mul_assoc] using eC
  · rw [← hX]; exact eB
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, lowerG_coe, upperG_coe, levG_coe, hua, blocks6_mul, blocks6_mul]
  refine blocks6_ext ?_ ?_ ?_ ?_ <;>
    simp only [blkA_blocks6, blkB_blocks6, blkC_blocks6, blkD_blocks6, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  · rfl
  · exact eB
  · exact eC
  · rw [← hX] at *
    rw [eD]

theorem blkA_det_fixed (hσσ : ∀ x, σ (σ x) = x) {A : GL (Fin 6) K} (hA : A ∈ SUn σ 6)
    (ha : IsUnit (blkA (A : Matrix (Fin 6) (Fin 6) K))) :
    σ (blkA (A : Matrix (Fin 6) (Fin 6) K)).det = (blkA (A : Matrix (Fin 6) (Fin 6) K)).det := by
  obtain ⟨S₁, S₂, h₁, h₂, hdec, -, -⟩ := cell_of_blockinv σ hA.1 ha
  have hd : (A : Matrix (Fin 6) (Fin 6) K).det = 1 := hA.2
  rw [hdec] at hd
  simp only [Units.val_mul, Matrix.det_mul, lowerG_det, upperG_det, levG_det, one_mul, mul_one] at hd
  have hua : ((ha.unit : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = blkA (A : Matrix (Fin 6) (Fin 6) K) :=
    ha.unit_spec
  rw [hua] at hd
  have hne : σ (blkA (A : Matrix (Fin 6) (Fin 6) K)).det ≠ 0 := by
    have := ((Matrix.isUnit_iff_isUnit_det _).1 ha).ne_zero
    simpa using this
  field_simp at hd
  exact hd.symm

end CFSG.LeanEval.Ore.SUn
