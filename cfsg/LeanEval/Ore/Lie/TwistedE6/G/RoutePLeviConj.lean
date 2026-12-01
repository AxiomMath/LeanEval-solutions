module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-!
# ²E₆ Levi factor, `SL₃`: the predicate `Good` and conjugation of regular unipotents

`Good A`: `A = B n B⁻¹ n⁻¹` with `(B - 1)³ = 0`, `det n = 1`.  It is invariant under `GL₃`-
conjugation.  `conj_of_cube`: two unipotent `X`, `Y` with `[N²v | Nv | v]`-frames whose
determinants differ by a nonzero cube are `SL₃`-conjugate.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6G.LeviMat

open Matrix

variable {F : Type} [Field F]

local notation "M3" => Matrix (Fin 3) (Fin 3) F

/-- `A = B n B⁻¹ n⁻¹` with `B` unipotent and `det B = det n = 1` -/
@[expose] def Good (A : M3) : Prop :=
  ∃ B n : M3, (B - 1) ^ 3 = 0 ∧ B.det = 1 ∧ n.det = 1 ∧ A = B * n * B⁻¹ * n⁻¹

theorem conj_pow {P X : M3} (h2 : P⁻¹ * P = 1) (k : ℕ) :
    (P * X * P⁻¹) ^ (k + 1) = P * X ^ (k + 1) * P⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ X (k + 1)]
    simp only [mul_assoc]
    rw [← mul_assoc P⁻¹ P, h2, one_mul]

theorem good_conj {A P : M3} (hP : IsUnit P.det) (hA : Good A) : Good (P * A * P⁻¹) := by
  obtain ⟨B, n, hB, hBd, hn, rfl⟩ := hA
  have h1 : P * P⁻¹ = 1 := mul_nonsing_inv P hP
  have h2 : P⁻¹ * P = 1 := nonsing_inv_mul P hP
  have hBu : IsUnit B.det := by rw [hBd]; exact isUnit_one
  have hnu : IsUnit n.det := by rw [hn]; exact isUnit_one
  have hdet : ∀ X : M3, (P * X * P⁻¹).det = X.det := fun X => by
    rw [det_mul, det_mul, mul_comm P.det, mul_assoc, ← det_mul, h1, det_one, mul_one]
  refine ⟨P * B * P⁻¹, P * n * P⁻¹, ?_, by rw [hdet, hBd], by rw [hdet, hn], ?_⟩
  · have : P * B * P⁻¹ - 1 = P * (B - 1) * P⁻¹ := by
      rw [mul_sub, sub_mul, mul_one, h1]
    rw [this, conj_pow h2 2, hB, mul_zero, zero_mul]
  · have hi : ∀ X : M3, IsUnit X.det → (P * X * P⁻¹)⁻¹ = P * X⁻¹ * P⁻¹ := fun X hX => by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv P hP, mul_assoc]
    rw [hi B hBu, hi n hnu]
    simp only [mul_assoc]
    rw [← mul_assoc P⁻¹ P, h2, one_mul, ← mul_assoc P⁻¹ P, h2, one_mul, ← mul_assoc P⁻¹ P, h2,
      one_mul]

/-- the frame `[N²v | Nv | v]` of `X = 1 + N` -/
@[expose] def frame (X : M3) (v : Fin 3 → F) : M3 :=
  Matrix.of fun i j => (![((X - 1) * (X - 1)) *ᵥ v, (X - 1) *ᵥ v, v] j) i

/-- the regular unipotent Jordan block -/
@[expose] def Jb : M3 := !![1, 1, 0; 0, 1, 1; 0, 0, 1]

theorem mul_eq_of_cols (M g : M3) : M * g = Matrix.of fun i j => (M *ᵥ fun k => g k j) i := by
  ext i j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem frame_mul {X : M3} (hX : (X - 1) ^ 3 = 0) (v : Fin 3 → F) :
    X * frame X v = frame X v * Jb := by
  have h3 : (X - 1) * (X - 1) * (X - 1) = 0 := by rw [← hX]; noncomm_ring
  have e0 : X * ((X - 1) * (X - 1)) = (X - 1) * (X - 1) := by
    have : X * ((X - 1) * (X - 1)) = (X - 1) * (X - 1) + (X - 1) * (X - 1) * (X - 1) := by
      noncomm_ring
    rw [this, h3, add_zero]
  have e1 : X * (X - 1) = (X - 1) + (X - 1) * (X - 1) := by noncomm_ring
  have e2 : X = 1 + (X - 1) := by abel
  rw [mul_eq_of_cols]
  ext i j
  fin_cases j
  · simp only [frame, Jb, of_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp [Matrix.mulVec_mulVec, e0]
  · simp only [frame, Jb, of_apply, Matrix.mul_apply, Fin.sum_univ_three]
    simp [Matrix.mulVec_mulVec, e1, Matrix.add_mulVec]
    ring
  · simp only [frame, Jb, of_apply, Matrix.mul_apply, Fin.sum_univ_three]
    have : X *ᵥ v = v + (X - 1) *ᵥ v := by
      conv_lhs => rw [e2]
      rw [Matrix.add_mulVec, Matrix.one_mulVec]
    simp [this]
    ring

/-- two unipotents whose frames have determinants differing by a cube are `SL₃`-conjugate -/
theorem conj_of_cube {X Y : M3} (hX : (X - 1) ^ 3 = 0) (hY : (Y - 1) ^ 3 = 0) (v w : Fin 3 → F)
    {γ : F} (hγ : γ ≠ 0) (hdX : (frame X v).det ≠ 0)
    (h : γ ^ 3 * (frame X v).det = (frame Y w).det) :
    ∃ n : M3, n.det = 1 ∧ Y = n * X * n⁻¹ := by
  set gX := frame X v
  set gY := frame Y w
  have hdY : gY.det ≠ 0 := by rw [← h]; exact mul_ne_zero (pow_ne_zero 3 hγ) hdX
  have uX : IsUnit gX.det := isUnit_iff_ne_zero.2 hdX
  have uY : IsUnit gY.det := isUnit_iff_ne_zero.2 hdY
  set n : M3 := γ⁻¹ • (gY * gX⁻¹) with hn
  have hdn : n.det = 1 := by
    rw [hn, Matrix.det_smul, Fintype.card_fin, det_mul, det_nonsing_inv, ← h, Ring.inverse_eq_inv']
    field_simp
  have hnu : IsUnit n.det := by rw [hdn]; exact isUnit_one
  refine ⟨n, hdn, ?_⟩
  have hXg : gX⁻¹ * X = Jb * gX⁻¹ := by
    have := frame_mul hX v
    calc gX⁻¹ * X = gX⁻¹ * (X * gX) * gX⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_nonsing_inv _ uX, mul_one]
      _ = gX⁻¹ * (gX * Jb) * gX⁻¹ := by rw [this]
      _ = Jb * gX⁻¹ := by rw [← mul_assoc, nonsing_inv_mul _ uX, one_mul]
  have hYn : Y * n = n * X := by
    rw [hn, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, frame_mul hY w, mul_assoc, mul_assoc,
      hXg]
  calc Y = Y * n * n⁻¹ := by rw [mul_assoc, mul_nonsing_inv _ hnu, mul_one]
    _ = n * X * n⁻¹ := by rw [hYn]

theorem inv_of_unip {X : M3} (hX : (X - 1) ^ 3 = 0) : X⁻¹ = 1 - (X - 1) + (X - 1) * (X - 1) := by
  refine Matrix.inv_eq_right_inv ?_
  have : X * (1 - (X - 1) + (X - 1) * (X - 1)) = 1 + (X - 1) ^ 3 := by noncomm_ring
  rw [this, hX, add_zero]

theorem inv_unip {X : M3} (hX : (X - 1) ^ 3 = 0) : (X⁻¹ - 1) ^ 3 = 0 := by
  rw [inv_of_unip hX]
  have h3 : (X - 1) * (X - 1) * (X - 1) = 0 := by rw [← hX]; noncomm_ring
  have : (1 - (X - 1) + (X - 1) * (X - 1) - 1) ^ 3 =
      ((X - 1) * (X - 1) * (X - 1)) * (-1 + 3 * (X - 1) - 3 * ((X - 1) * (X - 1)) +
        (X - 1) * (X - 1) * (X - 1)) := by noncomm_ring
  rw [this, h3, zero_mul]

theorem det_inv_unip {X : M3} (hX : (X - 1) ^ 3 = 0) (hd : X.det = 1) : X⁻¹.det = 1 := by
  rw [det_nonsing_inv, hd, Ring.inverse_one]

theorem frame_inv_det {X : M3} (hX : (X - 1) ^ 3 = 0) (v : Fin 3 → F) :
    (frame X⁻¹ v).det = -(frame X v).det := by
  have h3 : (X - 1) * (X - 1) * (X - 1) = 0 := by rw [← hX]; noncomm_ring
  have e1 : X⁻¹ - 1 = -(X - 1) + (X - 1) * (X - 1) := by rw [inv_of_unip hX]; abel
  have e2 : (X⁻¹ - 1) * (X⁻¹ - 1) = (X - 1) * (X - 1) := by
    rw [e1]
    have : (-(X - 1) + (X - 1) * (X - 1)) * (-(X - 1) + (X - 1) * (X - 1)) =
        (X - 1) * (X - 1) + ((X - 1) * (X - 1) * (X - 1)) * (-2 + (X - 1)) := by noncomm_ring
    rw [this, h3, zero_mul, add_zero]
  have hf : frame X⁻¹ v = Matrix.of fun i j =>
      (![((X - 1) * (X - 1)) *ᵥ v, -((X - 1) *ᵥ v) + ((X - 1) * (X - 1)) *ᵥ v, v] j) i := by
    ext i j
    fin_cases j
    · simp [frame, e2]
    · simp [frame, e1, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.sub_mulVec]
      try ring
    · simp [frame]
  rw [hf, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [frame]
  ring

end CFSG.LeanEval.Ore.TwistedE6G.LeviMat
