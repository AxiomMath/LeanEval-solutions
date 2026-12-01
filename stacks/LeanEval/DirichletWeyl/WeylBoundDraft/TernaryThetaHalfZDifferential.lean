module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfSummandDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetZDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfZDifferential
open UpperHalfPlane Complex Set Filter TernaryThetaCoordinates
open TernaryThetaHalfZRegularity TernaryThetaHalfSummandDifferential
open TernaryThetaSummandDifferential (weightLap)
open scoped ContDiff
open TernaryThetaRectangularDiscriminant
variable (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R] (r : Residues M R)

def ordinary (τ : ℍ) (p : ℝ×ℝ) : ℂ :=
  TernaryThetaHalfSummandDifferential.normalized odd M R r (logPoint (p.1,Real.log p.2)) τ

omit [NeZero M] [NeZero R] in
lemma ordinary_eq_tsum (τ : ℍ) (p : ℝ×ℝ) :
    ordinary odd M R r τ p=∑'w,logTerm odd M R r τ w (p.1,Real.log p.2) := TernaryThetaHalfSummandDifferential.normalized_eq_tsum odd M R r τ _

lemma contDiffOn_ordinary (τ : ℍ) :
    ContDiffOn ℝ ∞ (ordinary odd M R r τ) EisensteinSpatialDerivatives.upper := by
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ×ℝ => (p.1,Real.log p.2)) EisensteinSpatialDerivatives.upper :=
    contDiffOn_fst.prodMk (contDiffOn_snd.log (fun p hp => ne_of_gt hp))
  exact (contDiff_normalized odd M R r τ).comp_contDiffOn hc

omit [NeZero M] [NeZero R] in
lemma ordinary_onH (τ : ℍ) :
    ComplexPlaneLaplacian.onH (ordinary odd M R r τ)=fun z => TernaryThetaHalfSummandDifferential.normalized odd M R r z τ := by
  funext z
  have he : logPoint (z.re,Real.log z.im)=z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · rfl
    · exact Real.exp_log z.im_pos
  exact congrArg (fun p => TernaryThetaHalfSummandDifferential.normalized odd M R r p τ) he

lemma second_x (τ : ℍ) (x y : ℝ) (hy : 0<y) :
    iteratedDeriv 2 (fun t => ordinary odd M R r τ (t,y)) x=
      ∑'w,iteratedDeriv 2 (fun t => summand odd M R r w t y τ.re τ.im) x := by
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => (t,Real.log y)) x :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  simp_rw [ordinary_eq_tsum]
  rw [CompactSmoothSeriesCurve.second_comp (logTerm_smooth odd M R r τ) (logTerm_bounds odd M R r τ) hc]
  apply tsum_congr
  intro w
  congr 1
  funext t
  exact logTerm_eq_summand odd M R r τ w t y hy

lemma second_y (τ : ℍ) (x y : ℝ) (hy : 0<y) :
    iteratedDeriv 2 (fun t => ordinary odd M R r τ (x,t)) y=
      ∑'w,iteratedDeriv 2 (fun t => summand odd M R r w x t τ.re τ.im) y := by
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => (x,Real.log t)) y :=
    contDiffAt_const.prodMk (contDiffAt_id.log hy.ne')
  simp_rw [ordinary_eq_tsum]
  rw [CompactSmoothSeriesCurve.second_comp (logTerm_smooth odd M R r τ) (logTerm_bounds odd M R r τ) hc]
  apply tsum_congr
  intro w
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
  exact logTerm_eq_summand odd M R r τ w x t ht

lemma summable_second_x (τ : ℍ) (x y : ℝ) (hy : 0<y) :
    Summable (fun w => iteratedDeriv 2 (fun t => summand odd M R r w t y τ.re τ.im) x) := by
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => (t,Real.log y)) x :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  apply (CompactSmoothSeriesCurve.summable_second_comp (logTerm_smooth odd M R r τ) (logTerm_bounds odd M R r τ) hc).congr
  intro w
  congr 1
  funext t
  exact logTerm_eq_summand odd M R r τ w t y hy

lemma summable_second_y (τ : ℍ) (x y : ℝ) (hy : 0<y) :
    Summable (fun w => iteratedDeriv 2 (fun t => summand odd M R r w x t τ.re τ.im) y) := by
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => (x,Real.log t)) y :=
    contDiffAt_const.prodMk (contDiffAt_id.log hy.ne')
  apply (CompactSmoothSeriesCurve.summable_second_comp (logTerm_smooth odd M R r τ) (logTerm_bounds odd M R r τ) hc).congr
  intro w
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
  exact logTerm_eq_summand odd M R r τ w x t ht

lemma Delta_eq_tsum (z τ : ℍ) :
    CompactQuotientGreen.Delta (fun p => TernaryThetaHalfSummandDifferential.normalized odd M R r p τ) z=
      ∑'w,weightLap 0 (fun x y => summand odd M R r w x y τ.re τ.im) z.re z.im := by
  rw [←ordinary_onH odd M R r τ,ComplexPlaneLaplacian.Delta_onH ((contDiffOn_ordinary odd M R r τ).of_le (by simp))]
  unfold EisensteinLaplacian.hyperbolicLaplacian
  have he (f : ℝ→ℂ) (t : ℝ) : iteratedDeriv 2 f t=deriv (deriv f) t := by
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  simp_rw [←he]
  rw [second_x odd M R r τ z.re z.im z.im_pos,second_y odd M R r τ z.re z.im z.im_pos,
    ←(summable_second_x odd M R r τ z.re z.im z.im_pos).tsum_add (summable_second_y odd M R r τ z.re z.im z.im_pos),
    ←tsum_mul_left]
  apply tsum_congr
  intro w
  simp only [weightLap,ofReal_zero,mul_zero,zero_mul,add_zero,sub_zero,he]

end DirichletWeylBound.TernaryThetaHalfZDifferential
