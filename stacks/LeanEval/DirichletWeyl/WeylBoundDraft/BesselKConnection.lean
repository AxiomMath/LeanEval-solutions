module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselK
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselKConnection

open Complex MeasureTheory Set Filter
open scoped Topology

/-- The positive-axis Schläfli kernel, before its Gamma limit. -/
noncomputable def gammaKernel (ν : ℂ) (x v : ℝ) : ℂ :=
  Complex.exp (-(v : ℂ) - (x : ℂ)^2 / (4*(v : ℂ))) * (v : ℂ)^(ν-1)

lemma cpow_exp_real (u : ℝ) (ν : ℂ) :
    ((Real.exp u : ℝ) : ℂ)^ν = Complex.exp ((u : ℂ)*ν) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero u)),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]

lemma gammaKernel_exp (ν : ℂ) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (Real.exp u : ℝ) • gammaKernel ν (2*a) (Real.exp u) =
      (a : ℂ)^ν * BesselK.integrand ν (2*a) (u-Real.log a) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have huC : ((Real.exp u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero u)
  have hc : (2*a : ℝ) * Real.cosh (u-Real.log a) = Real.exp u + a^2/Real.exp u := by
    rw [Real.cosh_eq,Real.exp_sub,Real.exp_log ha,
      show -(u-Real.log a) = Real.log a-u by ring, Real.exp_sub,Real.exp_log ha]
    field_simp
  simp only [gammaKernel,BesselK.integrand,Complex.real_smul,← Complex.ofReal_cosh,
    Complex.cpow_def_of_ne_zero haC,← Complex.ofReal_log ha.le]
  rw [cpow_exp_real]
  rw [show ((Real.exp u : ℝ) : ℂ) = Complex.exp (u : ℂ) by simp,
    ← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  have hcC := congrArg (fun r : ℝ => (r : ℂ)) hc
  push_cast at hcC ⊢
  linear_combination hcC

/-- Exact change of variables in the actual K integral, with its conventional factor 1/2. -/
theorem gamma_representation (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (∫ v : ℝ in Ioi 0, gammaKernel ν x v) =
      2*((x/2 : ℝ) : ℂ)^ν * BesselK.K ν x := by
  rw [← integral_comp_exp]
  have he (u : ℝ) := gammaKernel_exp ν (show 0 < x/2 by positivity) u
  rw [show 2*(x/2) = x by ring] at he
  simp_rw [he]
  rw [integral_const_mul,integral_sub_right_eq_self,BesselK.K]
  ring

lemma norm_gammaKernel (ν : ℂ) (x : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖gammaKernel ν x v‖ = Real.exp (-v-x^2/(4*v))*v^(ν.re-1) := by
  rw [gammaKernel,norm_mul,Complex.norm_exp,Complex.norm_cpow_eq_rpow_re_of_pos hv]
  have he : (x : ℂ)^2/(4*(v : ℂ)) = ((x^2/(4*v) : ℝ) : ℂ) := by push_cast; rfl
  rw [he]
  simp only [sub_re,neg_re,ofReal_re,one_re]

lemma norm_gammaKernel_le (ν : ℂ) (x : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖gammaKernel ν x v‖ ≤ Real.exp (-v)*v^(ν.re-1) := by
  rw [norm_gammaKernel ν x hv]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hv.le _)
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ x^2/(4*v) := by positivity
  linarith

lemma measurable_gammaKernel (ν : ℂ) (x : ℝ) : Measurable (gammaKernel ν x) := by
  unfold gammaKernel
  fun_prop

lemma integrable_gammaKernel {ν : ℂ} (hν : 0 < ν.re) (x : ℝ) :
    IntegrableOn (gammaKernel ν x) (Ioi 0) := by
  apply (Real.GammaIntegral_convergent hν).mono' (measurable_gammaKernel ν x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact norm_gammaKernel_le ν x hv

/-- The exact scaled small-argument Gamma limit; no cancellation estimate is assumed. -/
theorem tendsto_scaled_K {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => 2*((x/2 : ℝ) : ℂ)^ν * BesselK.K ν x)
      (𝓝[>] 0) (𝓝 (Complex.Gamma ν)) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := 𝓝[>] (0 : ℝ))
    (F := gammaKernel ν) (f := fun v : ℝ => Complex.exp (-(v : ℂ))*(v : ℂ)^(ν-1))
    (fun v : ℝ => Real.exp (-v)*v^(ν.re-1))
    (Eventually.of_forall fun x => (measurable_gammaKernel ν x).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact norm_gammaKernel_le ν x hv)
    (Real.GammaIntegral_convergent hν) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hc : Continuous (fun x : ℝ => gammaKernel ν x v) := by unfold gammaKernel; fun_prop
      simpa only [gammaKernel,Complex.ofReal_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
        zero_div,sub_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  rw [Complex.Gamma_eq_integral hν,Complex.GammaIntegral]
  simp only [Complex.ofReal_exp,Complex.ofReal_neg]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact gamma_representation ν hx

end DirichletWeylBound.BesselKConnection
