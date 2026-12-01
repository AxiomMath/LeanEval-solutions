module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryCompletedFourierBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinSpatial
public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexIntegralHolomorphy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryCompletedFourierHolomorphy
open Classical Complex MeasureTheory Set
open BinaryThetaFourierCoefficients BinaryEpsteinContinuation
variable (q : ℕ) [NeZero q]

lemma continuous_entire (A : (Fin 2→Fin q)→ℂ) {y : ℝ} (hy : 0<y) (s : ℂ) :
    Continuous (fun x=>entire q A (point y hy x) s) := by
  have hp : Continuous (fun x : ℝ=>(point y hy x,s)) :=
    (BinaryThetaMellinFourier.continuous_point hy).prodMk continuous_const
  exact Continuous.comp (f:=fun x : ℝ=>(point y hy x,s))
    (g:=fun p : UpperHalfPlane × ℂ=>entire q A p.1 p.2)
    (BinaryEpsteinSpatial.continuous_entire q A) hp

/-- Both actual polar terms are spatial constants, so every nonzero Fourier coefficient is entire. -/
lemma completed_eq_entire (A : (Fin 2→Fin q)→ℂ) {y : ℝ} (hy : 0<y)
    (s : ℂ) {n : ℤ} (hn : n≠0) :
    UnitIntervalFourier.coeff (fun x=>completed q A (point y hy x) s) n=
      UnitIntervalFourier.coeff (fun x=>entire q A (point y hy x) s) n := by
  let c0 : ℂ := (1/s)*BinaryThetaDecay.zeroTerm q A
  let c1 : ℂ := ((q:ℂ)⁻¹/(1-s))*BinaryThetaDecay.zeroTerm q (BinaryThetaInversion.transform q A)
  simp_rw [completed_eq]
  change UnitIntervalFourier.coeff (fun x=>(entire q A (point y hy x) s-c0)-c1) n=_
  have hc : Continuous (fun x=>entire q A (point y hy x) s-c0) :=
    (continuous_entire q A hy s).sub continuous_const
  rw [BinaryCompletedDivisorMellin.coefficient_sub hc (g:=fun _=>c1) continuous_const,
    BinaryCompletedDivisorMellin.coefficient_const _ hn,sub_zero,
    BinaryCompletedDivisorMellin.coefficient_sub (continuous_entire q A hy s) (g:=fun _=>c0) continuous_const,
    BinaryCompletedDivisorMellin.coefficient_const _ hn,sub_zero]

/-- True holomorphy of the original entire numerator Fourier coefficient, from compact bounds. -/
lemma analytic_entire (A : (Fin 2→Fin q)→ℂ) {y : ℝ} (hy : 0<y) (n : ℤ) :
    AnalyticOnNhd ℂ (fun s=>UnitIntervalFourier.coeff (fun x=>entire q A (point y hy x) s) n) univ := by
  unfold UnitIntervalFourier.coeff
  refine ComplexIntegralHolomorphy.analyticOnNhd_integral _ ?_ isOpen_univ ?_ ?_
  · intro s
    exact (((CuspFourierPhase.smooth (-n)).continuous.mul (continuous_entire q A hy s)).aestronglyMeasurable).restrict
  · filter_upwards [] with x
    exact (differentiable_entire q A (point y hy x)).const_mul _ |>.differentiableOn
  · intro S hS hSD
    have hK := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).image
      (BinaryThetaMellinFourier.continuous_point hy)
    obtain ⟨C,hC⟩ := (hK.prod hS).exists_bound_of_continuousOn
      (BinaryEpsteinSpatial.continuous_entire q A).continuousOn
    refine ⟨fun _=>C,integrable_const C,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx s hs
    rw [norm_mul,CuspFourierPhase.norm_phase,one_mul]
    exact hC (point y hy x,s) ⟨mem_image_of_mem _ (Ico_subset_Icc_self hx),hs⟩

lemma analytic_completed (A : (Fin 2→Fin q)→ℂ) {y : ℝ} (hy : 0<y) {n : ℤ} (hn : n≠0) :
    AnalyticOnNhd ℂ (fun s=>UnitIntervalFourier.coeff (fun x=>completed q A (point y hy x) s) n) univ := by
  simp_rw [completed_eq_entire q A hy _ hn]
  exact analytic_entire q A hy n

end DirichletWeylBound.BinaryCompletedFourierHolomorphy
