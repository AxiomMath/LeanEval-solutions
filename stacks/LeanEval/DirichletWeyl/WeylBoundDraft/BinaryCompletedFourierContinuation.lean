module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryCompletedFourierHolomorphy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryCompletedFourierContinuation
open Classical Complex MeasureTheory Set
open BinaryThetaFourierCoefficients BinaryEpsteinContinuation
variable (q : ℕ) [NeZero q]

lemma analytic_divisor (K : ZMod q→ZMod q→ℂ) {n : ℤ} (hn : n≠0) :
    AnalyticOnNhd ℂ (fun s=>BoundaryDivisorCoefficient.value q K s n hn) univ := by
  intro s hs
  unfold BoundaryDivisorCoefficient.value
  apply Finset.analyticAt_fun_sum
  intro c hc
  have hc0 := BinaryCompletedFourierBessel.divisor_ne_zero q hn hc
  have hcC : (↑|c|:ℂ)≠0 := by exact_mod_cast (abs_ne_zero.mpr hc0)
  have hf : Differentiable ℂ (fun s : ℂ=>1-2*s) := by fun_prop
  exact ((hf.const_cpow (Or.inl hcC)).analyticAt s).mul analyticAt_const

lemma analytic_expression (K : ZMod q→ZMod q→ℂ) {y : ℝ} (hy : 0<y) {n : ℤ} (hn : n≠0) :
    AnalyticOnNhd ℂ (fun s=>(2*(q:ℂ)^s*(Real.sqrt y:ℂ)*(↑|n|:ℂ)^(s-1/2)*
        BesselK.K (s-1/2) (2*Real.pi*(↑|n|:ℝ)*y))*BoundaryDivisorCoefficient.value q K s n hn) univ := by
  intro s hs
  have hqC : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hnC : (↑|n|:ℂ)≠0 := by exact_mod_cast (abs_ne_zero.mpr hn)
  have hnR : 0<(↑|n|:ℝ) := by exact_mod_cast (abs_pos.mpr hn)
  have hQ : AnalyticAt ℂ (fun s : ℂ=>(q:ℂ)^s) s :=
    (differentiable_id.const_cpow (Or.inl hqC)).analyticAt s
  have hN : AnalyticAt ℂ (fun s : ℂ=>(↑|n|:ℂ)^(s-1/2)) s :=
    ((differentiable_id.sub_const (1/2:ℂ)).const_cpow (Or.inl hnC)).analyticAt s
  have hK : AnalyticAt ℂ (fun s : ℂ=>BesselK.K (s-1/2) (2*Real.pi*(↑|n|:ℝ)*y)) s :=
    ((BesselK.differentiable_K_order (show 0<2*Real.pi*(↑|n|:ℝ)*y by positivity)).comp
      (differentiable_id.sub_const (1/2:ℂ))).analyticAt s
  exact ((((analyticAt_const.mul hQ).mul analyticAt_const).mul hN).mul hK).mul
    ((analytic_divisor q K hn) s hs)

/-- The exact nonzero Fourier/Bessel formula holds for every complex parameter, including the
original totalized values at zero and one: their spatially constant pole terms vanish. -/
lemma coefficient (A : (Fin 2→Fin q)→ℂ)
    (hU : ∀c d b,BinaryThetaPartialPoisson.coefficient q A c (c*b+d)=
      BinaryThetaPartialPoisson.coefficient q A c d) {y : ℝ} (hy : 0<y) (s : ℂ)
    {n : ℤ} (hn : n≠0) :
    UnitIntervalFourier.coeff (fun x=>completed q A (point y hy x) s) n=
      (2*(q:ℂ)^s*(Real.sqrt y:ℂ)*(↑|n|:ℂ)^(s-1/2)*
        BesselK.K (s-1/2) (2*Real.pi*(↑|n|:ℝ)*y))*
          BoundaryDivisorCoefficient.value q (BinaryThetaPartialPoisson.coefficient q A) s n hn := by
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (BinaryCompletedFourierHolomorphy.analytic_completed q A hy hn)
    (analytic_expression q (BinaryThetaPartialPoisson.coefficient q A) hy hn)
    isPreconnected_univ (z₀:=(2:ℂ)) (mem_univ _) ?_ (mem_univ s)
  refine Filter.eventually_of_mem
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1<(2:ℂ).re)) ?_
  intro u hu
  exact BinaryCompletedFourierBessel.coefficient q A hU hy hu hn

end DirichletWeylBound.BinaryCompletedFourierContinuation
