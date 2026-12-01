module

public import LeanEval.Ore.Lie.GLNielsen.MrOne2
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# N5 `mr_one`, part 3: coprimality of the characteristic polynomials of `c Q⁻¹`, `c R⁻¹`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem aeval_charpoly_eq_det {L : Type*} [Field L] [Algebra K L] (Y : Matrix m m K) (a : L) :
    aeval a Y.charpoly = (Matrix.scalar m a - Y.map (algebraMap K L)).det := by
  rw [aeval_def, eval₂_eq_eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]

/-- a root `a` of the characteristic polynomial of `Y`, where `Y Q = c`, gives the root `c / a` of that of `Q`. -/
theorem root_of_inv {L : Type*} [Field L] [Algebra K L] {Y Q : Matrix m m K} {c : K} (hc : c ≠ 0)
    (h1 : Y * Q = c • 1) (a : L) (ha : aeval a Y.charpoly = 0) :
    a ≠ 0 ∧ aeval (algebraMap K L c / a) Q.charpoly = 0 := by
  classical
  set f := algebraMap K L with hf
  have hc' : f c ≠ 0 := by simpa [hf] using hc
  have hmap : Y.map f * Q.map f = f c • (1 : Matrix m m L) := by
    have := congrArg (fun M : Matrix m m K => M.map f) h1
    simpa [Matrix.map_mul, Matrix.map_smul', hf] using this
  rw [aeval_charpoly_eq_det] at ha
  have hdet : (Y.map f).det * (Q.map f).det = f c ^ Fintype.card m := by
    rw [← Matrix.det_mul, hmap, Matrix.det_smul, Matrix.det_one, mul_one]
  have hscal : (Matrix.scalar m a - Y.map f) * Q.map f = a • Q.map f - f c • (1 : Matrix m m L) := by
    rw [Matrix.sub_mul, hmap]
    simp [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  have hne : a ≠ 0 := by
    rintro rfl
    have h0 : (Y.map f).det = 0 := by
      have : (Matrix.scalar m (0 : L) - Y.map f) = (-1 : L) • Y.map f := by
        simp
      rw [this, Matrix.det_smul] at ha
      rcases mul_eq_zero.1 ha with h | h
      · exact absurd h (pow_ne_zero _ (by simp))
      · exact h
    rw [h0, zero_mul] at hdet
    exact pow_ne_zero _ hc' hdet.symm
  refine ⟨hne, ?_⟩
  rw [aeval_charpoly_eq_det]
  have hz : (a • Q.map f - f c • (1 : Matrix m m L)).det = 0 := by
    rw [← hscal, Matrix.det_mul, ha, zero_mul]
  have hq : a • Q.map f - f c • (1 : Matrix m m L) = a • (Q.map f - (f c / a) • 1) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ hne]
  rw [hq, Matrix.det_smul] at hz
  have hz2 : (Q.map f - (f c / a) • (1 : Matrix m m L)).det = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h (pow_ne_zero _ hne)
    · exact h
  have : (Matrix.scalar m (f c / a) - Q.map f) = (-1 : L) • (Q.map f - (f c / a) • (1 : Matrix m m L)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply, Matrix.one_apply]
  rw [this, Matrix.det_smul, hz2, mul_zero]

theorem coprime_charpoly_of_inv {Y Q : Matrix m m K} {Y2 Q2 : Matrix n n K} {c : K} (hc : c ≠ 0)
    (h1 : Y * Q = c • 1) (h2 : Y2 * Q2 = c • 1) (hcop : IsCoprime Q.charpoly Q2.charpoly) :
    IsCoprime Y.charpoly Y2.charpoly := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)]
  intro a
  by_contra hcon
  push Not at hcon
  obtain ⟨-, r1⟩ := root_of_inv hc h1 a hcon.1
  obtain ⟨-, r2⟩ := root_of_inv hc h2 a hcon.2
  rcases (Polynomial.isCoprime_iff_aeval_ne_zero Q.charpoly Q2.charpoly).1 hcop
    (A := AlgebraicClosure K) (algebraMap K _ c / a) with h | h
  · exact h r1
  · exact h r2

end CFSG.LeanEval.Ore.GLNielsen
