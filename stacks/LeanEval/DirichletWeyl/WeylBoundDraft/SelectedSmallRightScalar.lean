module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreHalfCancellation

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.SelectedSmallRightScalar
open Real

/-- The exact original right-line cancellation retains the true spatial height. -/
lemma scalar {q X L H a P : ℝ} (hq : 0<q) (hX : 0<X) (hL : 0<L)
    (hH : H=X*(q*L)) (hP : P=a*H*L) :
    H/(q^3*L^2)*P*X^(-3/2:ℝ)=a*Real.sqrt (H*L)/q^(3/2:ℝ) := by
  have hqhalf : q^(3/2:ℝ)=q*Real.sqrt q := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hq,Real.rpow_one,←Real.sqrt_eq_rpow]
  have hXhalf : X^(-3/2:ℝ)=(X*Real.sqrt X)⁻¹ := by
    rw [show (-3/2:ℝ)=-(1+1/2) by norm_num,Real.rpow_neg hX.le,
      Real.rpow_add hX,Real.rpow_one,←Real.sqrt_eq_rpow]
  rw [hP,hH,hqhalf,hXhalf]
  rw [show X*(q*L)*L=X*q*L^2 by ring,Real.sqrt_mul (mul_pos hX hq).le,
    Real.sqrt_mul hX.le,Real.sqrt_sq_eq_abs,abs_of_pos hL]
  field_simp [hq.ne',hL.ne',hX.ne',(Real.sqrt_pos.mpr hX).ne',
    (Real.sqrt_pos.mpr hq).ne']
  linear_combination -a*(Real.sq_sqrt hX.le)

lemma product_right (L : Fin 4→ℝ) (hL : ∀i,0<L i) (c : ℝ) :
    (∏i,L i^(1+c))=(∏i,L i)*(∏i,L i)^c := by
  simp_rw [Real.rpow_add (hL _),Real.rpow_one]
  rw [Finset.prod_mul_distrib,Real.finsetProd_rpow Finset.univ L (fun i _=>(hL i).le)]

end DirichletWeylBound.SelectedSmallRightScalar
