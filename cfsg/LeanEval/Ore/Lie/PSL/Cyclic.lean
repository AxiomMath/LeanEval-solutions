module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Regular unipotent matrices

Regular unipotent matrices (`A - 1` nilpotent of full index) are exactly the conjugates of the
shift matrix; any two are conjugate.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- `A` is a regular unipotent matrix: `A - 1` is nilpotent of full index `n`. -/
@[expose] def IsRegUnip (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (A - 1) ^ (n - 1) ≠ 0 ∧ (A - 1) ^ n = 0

/-- the lower shift `e_j ↦ e_{j+1}` -/
@[expose] def shiftMat (n : ℕ) (K : Type*) [Field K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun k j => if k.val = j.val + 1 then 1 else 0

theorem linIndep_iter {N : Matrix (Fin n) (Fin n) K} {v : Fin n → K}
    (h1 : (N ^ (n - 1)) *ᵥ v ≠ 0) (h2 : (N ^ n) = 0) :
    LinearIndependent K (fun j : Fin n => (N ^ j.val) *ᵥ v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ j (hj : j < n), c ⟨j, hj⟩ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have h := congrArg (fun w => (N ^ (n - 1 - j)) *ᵥ w) hc
      simp only [mulVec_zero, mulVec_sum, mulVec_smul, mulVec_mulVec, ← pow_add] at h
      rw [Finset.sum_eq_single ⟨j, hj⟩] at h
      · have e : n - 1 - j + j = n - 1 := by omega
        simp only [e] at h
        exact (smul_eq_zero.1 h).resolve_right h1
      · intro i _ hi
        rcases lt_or_gt_of_ne (show i.val ≠ j from fun h => hi (Fin.ext h)) with hij | hij
        · have hc0 : c i = 0 := ih i.val hij i.2
          rw [hc0, zero_smul]
        · have e : n - 1 - j + i.val = n + (n - 1 - j + i.val - n) := by omega
          rw [e, pow_add, h2, zero_mul, zero_mulVec, smul_zero]
      · simp
  intro i
  exact key i.val i.2

theorem exists_vec_ne_zero {M : Matrix (Fin n) (Fin n) K} (h : M ≠ 0) : ∃ v, M *ᵥ v ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  ext i j
  have := congrFun (hc (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem regUnip_exists {A : Matrix (Fin n) (Fin n) K} (h : IsRegUnip A) :
    ∃ S : Matrix (Fin n) (Fin n) K, IsUnit S ∧ A * S = S * (1 + shiftMat n K) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨v, hv⟩ := exists_vec_ne_zero h1
  set N := A - 1 with hN
  let S : Matrix (Fin n) (Fin n) K := Matrix.of fun (i j : Fin n) => ((N ^ j.val) *ᵥ v) i
  refine ⟨S, ?_, ?_⟩
  · rw [← Matrix.linearIndependent_cols_iff_isUnit]
    exact linIndep_iter hv h2
  · have hA : A = N + 1 := by rw [hN]; abel
    have key : N * S = S * shiftMat n K := by
      ext i j
      have hL : (N * S) i j = ((N ^ (j.val + 1)) *ᵥ v) i := by
        rw [pow_succ', ← mulVec_mulVec]
        simp [S, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hL, Matrix.mul_apply]
      by_cases hj : j.val + 1 < n
      · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
        · simp [S, shiftMat]
        · intro k _ hk
          have : k.val ≠ j.val + 1 := fun h => hk (Fin.ext h)
          simp [shiftMat, this]
        · simp
      · have hz : (N ^ (j.val + 1)) = 0 := by
          have : j.val + 1 = n := by have := j.2; omega
          rw [this]; exact h2
        rw [hz]
        simp only [zero_mulVec, Pi.zero_apply]
        symm
        apply Finset.sum_eq_zero
        intro k _
        have : k.val ≠ j.val + 1 := by have := k.2; omega
        simp [shiftMat, this]
    rw [hA, add_mul, mul_add, key, mul_one, one_mul, add_comm]

theorem regUnip_conj {A B : Matrix (Fin n) (Fin n) K} (hA : IsRegUnip A) (hB : IsRegUnip B) :
    ∃ T : Matrix (Fin n) (Fin n) K, IsUnit T ∧ T * A = B * T := by
  obtain ⟨SA, hSA, eA⟩ := regUnip_exists hA
  obtain ⟨SB, hSB, eB⟩ := regUnip_exists hB
  have dA : IsUnit SA.det := (Matrix.isUnit_iff_isUnit_det SA).1 hSA
  have dB : IsUnit SB.det := (Matrix.isUnit_iff_isUnit_det SB).1 hSB
  refine ⟨SB * SA⁻¹, ?_, ?_⟩
  · exact hSB.mul ((Matrix.isUnit_nonsing_inv_iff).2 hSA)
  · have h1 : SA⁻¹ * A = (1 + shiftMat n K) * SA⁻¹ := by
      calc SA⁻¹ * A = SA⁻¹ * A * (SA * SA⁻¹) := by rw [Matrix.mul_nonsing_inv _ dA, mul_one]
        _ = SA⁻¹ * (A * SA) * SA⁻¹ := by simp only [mul_assoc]
        _ = (1 + shiftMat n K) * SA⁻¹ := by
          rw [eA]; simp only [← mul_assoc]; rw [Matrix.nonsing_inv_mul _ dA, one_mul]
    calc SB * SA⁻¹ * A = SB * (SA⁻¹ * A) := by rw [mul_assoc]
      _ = SB * ((1 + shiftMat n K) * SA⁻¹) := by rw [h1]
      _ = (SB * (1 + shiftMat n K)) * SA⁻¹ := by rw [mul_assoc]
      _ = (B * SB) * SA⁻¹ := by rw [← eB]
      _ = B * (SB * SA⁻¹) := by rw [mul_assoc]

end CFSG.LeanEval.Ore
