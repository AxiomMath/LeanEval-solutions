module
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.SinhNearHalfScalar
open Real

/-- Exact scalar half-contour cancellation for the original nearzero H amplitude. -/
lemma cancel {q L a P : ℝ} (hq : 0<q) (hL : 0<L) (ha : 0≤a)
    (hP : P=a*q*L^2) : 1/(q^2*L)*Real.sqrt P*q^(3/2:ℝ)=Real.sqrt a := by
  have hqhalf : q^(3/2:ℝ)=q*Real.sqrt q := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hq,Real.rpow_one,←Real.sqrt_eq_rpow]
  have hroot : Real.sqrt P=Real.sqrt a*Real.sqrt q*L := by
    rw [hP,Real.sqrt_mul (mul_nonneg ha hq.le),Real.sqrt_mul ha,Real.sqrt_sq_eq_abs,abs_of_pos hL]
  rw [hroot,hqhalf]
  field_simp [hq.ne',hL.ne']
  linear_combination Real.sqrt a*(Real.sq_sqrt hq.le)
end DirichletWeylBound.SinhNearHalfScalar
