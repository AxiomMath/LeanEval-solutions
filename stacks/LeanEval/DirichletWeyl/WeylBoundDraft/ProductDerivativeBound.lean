module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ProductDerivativeBound
variable {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The exact product-space chain rule costs the two genuine partial derivative norms. -/
theorem norm_deriv_comp_le {F : ℝ × P → G} {g : ℝ → ℝ} {h : ℝ → P}
    {t g' : ℝ} {h' : P} (hF : DifferentiableAt ℝ F (g t,h t))
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    ‖deriv (fun v => F (g v,h v)) t‖ ≤
      ‖fderiv ℝ (fun u => F (u,h t)) (g t)‖*|g'|+
        ‖fderiv ℝ (fun p => F (g t,p)) (h t)‖*‖h'‖ := by
  let L := fderiv ℝ F (g t,h t)
  have hc := hF.hasFDerivAt.comp_hasDerivAt t (hg.prodMk hh)
  have hl : fderiv ℝ (fun u => F (u,h t)) (g t)=L.comp (ContinuousLinearMap.inl ℝ ℝ P) := by
    have hp : HasFDerivAt (fun u : ℝ => (u,h t)) (ContinuousLinearMap.inl ℝ ℝ P) (g t) := by
      simpa only [ContinuousLinearMap.inl,id_eq] using
        (hasFDerivAt_id (𝕜 := ℝ) (g t)).prodMk (hasFDerivAt_const (h t) (g t))
    exact (hF.hasFDerivAt.comp (g t) hp).fderiv
  have hr : fderiv ℝ (fun p => F (g t,p)) (h t)=L.comp (ContinuousLinearMap.inr ℝ ℝ P) := by
    have hp : HasFDerivAt (fun p : P => (g t,p)) (ContinuousLinearMap.inr ℝ ℝ P) (h t) := by
      simpa only [ContinuousLinearMap.inr,id_eq] using
        (hasFDerivAt_const (g t) (h t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (h t))
    exact (hF.hasFDerivAt.comp (h t) hp).fderiv
  have hc' : deriv (fun v => F (g v,h v)) t=L (g',h') := hc.deriv
  rw [hc',hl,hr]
  have he : (g',h')=(g',0)+(0,h') := by simp
  change ‖L (g',h')‖ ≤ _
  rw [he,map_add]
  apply (norm_add_le _ _).trans
  exact add_le_add (by simpa only [Real.norm_eq_abs,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply] using (L.comp (ContinuousLinearMap.inl ℝ ℝ P)).le_opNorm g')
    (by simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply] using
      (L.comp (ContinuousLinearMap.inr ℝ ℝ P)).le_opNorm h')

end DirichletWeylBound.ProductDerivativeBound
