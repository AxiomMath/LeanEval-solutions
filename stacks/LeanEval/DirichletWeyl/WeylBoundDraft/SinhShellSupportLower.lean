module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellScaleSupport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhShellSupportLower
open ProductMellin CubicPhaseMellin GaussianTransverseChart

/-- The original retained height support forces the genuine oscillation scale Tr
to dominate the original radius, with no large-radius assumption. -/
lemma height {C T X r R u : ℝ}{z : Space 4}
    (hX : 0<X)(hr : 0<r)(hXT : X≤16*T)(he : Real.exp u=X*r)
    (hz : Real.exp (z 3)≤C)(hheight : R/2≤Real.exp (u+z 3)) :
    R≤32*C*(T*r) := by
  have hT : 0<T := by linarith only [hX,hXT]
  have hh : Real.exp (u+z 3)≤16*C*(T*r) := by
    rw [Real.exp_add,he]
    calc
      _ ≤ (16*T)*r*C := by gcongr
      _ = _ := by ring
  linarith only [hh,hheight]

/-- The same literal support also forces the distinct scalar phase U_phase to
dominate R; no identification of U_phase with arithmetic T²/X is used. -/
lemma phase {C R u U : ℝ}{a : Fin 3→ℝ}{z : Space 4}
    (hU : U=Real.exp u*(a 0*a 1*a 2))(hz : ratio (expPoint z)≤C)
    (ha : scaled a z∈AdmissibleShortSinhShellSupport.parameterBox)
    (hheight : R/2≤Real.exp (u+z 3)) : R≤8192*C*U := by
  have hp := SinhShellScaleSupport.parameter_product_lower ha
  have hid : U*ratio (expPoint z)=Real.exp (u+z 3)*(scaled a z 0*scaled a z 1*scaled a z 2) := by
    rw [hU,SinhShellScaleSupport.product_identity]
  have hU0 : 0<U := by
    have hm : 0<U*ratio (expPoint z) := by rw [hid];positivity
    exact pos_of_mul_pos_left hm (ratio_pos (expPoint_pos z)).le
  have hlow : Real.exp (u+z 3)/4096≤U*ratio (expPoint z) := by
    rw [hid]
    calc
      _ = Real.exp (u+z 3)*(1/4096) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
  have hupp : U*ratio (expPoint z)≤U*C := mul_le_mul_of_nonneg_left hz hU0.le
  nlinarith only [hheight,hlow,hupp]

end DirichletWeylBound.SinhShellSupportLower
