module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetZRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactSmoothSeriesCurve
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSummandDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexPlaneLaplacian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaCosetZDifferential
open UpperHalfPlane Set Filter Complex
open TernaryThetaCoordinates TernaryThetaCosetKernel TernaryThetaDiscriminant
open TernaryThetaCosetZRegularity TernaryThetaSummandDifferential
open scoped ContDiff

/-- The normalized summand in the global z chart. -/
def logTerm (N : ℕ) (r : Residues N) (τ : ℍ) (w : Fin 3 → ℤ) (p : ℝ × ℝ) : ℂ :=
  (Real.sqrt τ.im : ℂ) * term N r (logPoint p) τ w

lemma logTerm_smooth (N : ℕ) (r : Residues N) (τ : ℍ) (w : Fin 3 → ℤ) :
    ContDiff ℝ ∞ (logTerm N r τ w) :=
  contDiff_const.mul (contDiff_scalarTerm τ.re τ.im (point N r w))

lemma logTerm_bounds (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) (n : ℕ) :
    CompactSmoothSeries.HasCompactBounds (fun w => iteratedFDeriv ℝ n (logTerm N r τ w)) := by
  intro K hK
  obtain ⟨b,hb,h⟩ := compact_derivative_bounds N r τ n K hK
  refine ⟨(fun w => ‖(Real.sqrt τ.im : ℂ)‖ * b w),hb.mul_left _,fun w p hp => ?_⟩
  change ‖iteratedFDeriv ℝ n (fun q => (Real.sqrt τ.im : ℂ) • term N r (logPoint q) τ w) p‖ ≤ _
  have hf : ContDiffAt ℝ n (fun q => term N r (logPoint q) τ w) p :=
    (contDiff_scalarTerm τ.re τ.im (point N r w)).contDiffAt.of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply' (a:=(Real.sqrt τ.im : ℂ)) hf,norm_smul]
  exact mul_le_mul_of_nonneg_left (h w p hp) (norm_nonneg _)

def ordinary (N : ℕ) (r : Residues N) (τ : ℍ) (p : ℝ × ℝ) : ℂ :=
  normalized N r (logPoint (p.1,Real.log p.2)) τ

lemma ordinary_eq_tsum (N : ℕ) (r : Residues N) (τ : ℍ) (p : ℝ × ℝ) :
    ordinary N r τ p = ∑' w, logTerm N r τ w (p.1,Real.log p.2) := by
  simp only [ordinary,normalized,raw,logTerm,tsum_mul_left]

lemma logPoint_coordinates (x y : ℝ) (hy : 0 < y) :
    (logPoint (x,Real.log y)).re = x ∧ (logPoint (x,Real.log y)).im = y :=
  ⟨rfl,Real.exp_log hy⟩

lemma logTerm_eq_kernel (N : ℕ) (r : Residues N) (τ : ℍ) (w : Fin 3 → ℤ)
    (x y : ℝ) (hy : 0 < y) : logTerm N r τ w (x,Real.log y) =
      kernel (2*Real.pi) x y τ.re τ.im (point N r w) := by
  have h := kernel_eq_scalarTerm (logPoint (x,Real.log y)) τ (point N r w)
  simpa only [logPoint_re,logPoint_im,Real.exp_log hy,term,logTerm] using h.symm

lemma contDiffOn_ordinary (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) :
    ContDiffOn ℝ ∞ (ordinary N r τ) EisensteinSpatialDerivatives.upper := by
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1,Real.log p.2)) EisensteinSpatialDerivatives.upper :=
    contDiffOn_fst.prodMk (contDiffOn_snd.log (fun p hp => ne_of_gt hp))
  exact (contDiff_normalized N r τ).comp_contDiffOn hc

lemma ordinary_onH (N : ℕ) (r : Residues N) (τ : ℍ) :
    ComplexPlaneLaplacian.onH (ordinary N r τ) = fun z => normalized N r z τ := by
  funext z
  have he : logPoint (z.re,Real.log z.im) = z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · rfl
    · exact Real.exp_log z.im_pos
  exact congrArg (fun p => normalized N r p τ) he

lemma second_x (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) (x y : ℝ) (hy : 0 < y) :
    iteratedDeriv 2 (fun t => ordinary N r τ (t,y)) x =
      ∑' w, iteratedDeriv 2 (fun t => kernel (2*Real.pi) t y τ.re τ.im (point N r w)) x := by
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => (t,Real.log y)) x :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  simp_rw [ordinary_eq_tsum]
  rw [CompactSmoothSeriesCurve.second_comp (logTerm_smooth N r τ) (logTerm_bounds N r τ) hc]
  apply tsum_congr
  intro w
  congr 1
  funext t
  exact logTerm_eq_kernel N r τ w t y hy

lemma second_y (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) (x y : ℝ) (hy : 0 < y) :
    iteratedDeriv 2 (fun t => ordinary N r τ (x,t)) y =
      ∑' w, iteratedDeriv 2 (fun t => kernel (2*Real.pi) x t τ.re τ.im (point N r w)) y := by
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => (x,Real.log t)) y :=
    contDiffAt_const.prodMk (contDiffAt_id.log hy.ne')
  simp_rw [ordinary_eq_tsum]
  rw [CompactSmoothSeriesCurve.second_comp (logTerm_smooth N r τ) (logTerm_bounds N r τ) hc]
  apply tsum_congr
  intro w
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
  exact logTerm_eq_kernel N r τ w x t ht

lemma summable_second_x (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) (x y : ℝ) (hy : 0 < y) :
    Summable (fun w => iteratedDeriv 2 (fun t => kernel (2*Real.pi) t y τ.re τ.im (point N r w)) x) := by
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => (t,Real.log y)) x :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have h := CompactSmoothSeriesCurve.summable_second_comp (logTerm_smooth N r τ) (logTerm_bounds N r τ) hc
  apply h.congr
  intro w
  congr 1
  funext t
  exact logTerm_eq_kernel N r τ w t y hy

lemma summable_second_y (N : ℕ) [NeZero N] (r : Residues N) (τ : ℍ) (x y : ℝ) (hy : 0 < y) :
    Summable (fun w => iteratedDeriv 2 (fun t => kernel (2*Real.pi) x t τ.re τ.im (point N r w)) y) := by
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => (x,Real.log t)) y :=
    contDiffAt_const.prodMk (contDiffAt_id.log hy.ne')
  have h := CompactSmoothSeriesCurve.summable_second_comp (logTerm_smooth N r τ) (logTerm_bounds N r τ) hc
  apply h.congr
  intro w
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
  exact logTerm_eq_kernel N r τ w x t ht

/-- The frozen geometric Laplacian commutes with the actual coset sum. -/
lemma Delta_eq_tsum (N : ℕ) [NeZero N] (r : Residues N) (z τ : ℍ) :
    CompactQuotientGreen.Delta (fun p => normalized N r p τ) z =
      ∑' w, weightLap 0 (fun x y => kernel (2*Real.pi) x y τ.re τ.im (point N r w)) z.re z.im := by
  rw [← ordinary_onH N r τ,ComplexPlaneLaplacian.Delta_onH ((contDiffOn_ordinary N r τ).of_le (by simp))]
  unfold EisensteinLaplacian.hyperbolicLaplacian
  have he (f : ℝ → ℂ) (t : ℝ) : iteratedDeriv 2 f t = deriv (deriv f) t := by
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  simp_rw [← he]
  rw [second_x N r τ z.re z.im z.im_pos,second_y N r τ z.re z.im z.im_pos,
    ← (summable_second_x N r τ z.re z.im z.im_pos).tsum_add (summable_second_y N r τ z.re z.im z.im_pos),
    ← tsum_mul_left]
  apply tsum_congr
  intro w
  simp only [weightLap,ofReal_zero,mul_zero,zero_mul,add_zero,sub_zero,he]

end DirichletWeylBound.TernaryThetaCosetZDifferential
