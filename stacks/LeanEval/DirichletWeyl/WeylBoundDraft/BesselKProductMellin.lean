module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKProductKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BesselKProductMellin
open Complex MeasureTheory Set

/-- Absolute convergence for the actual existing Bessel K product. -/
theorem integrable {mu nu s : ℂ} (h : |mu.re|+|nu.re|<s.re) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^(s-1)*BesselK.K mu x*BesselK.K nu x) (Ioi 0) := by
  have hi := (BesselKProductKernel.integrable h).integral_prod_left
  simp only [Function.uncurry] at hi
  simp_rw [BesselKProductKernel.integral_plane] at hi
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (4:ℂ)≠0)) _).mp hi

/-- The exact four-Gamma Mellin integral for the genuine complex-order K functions. -/
theorem integral {mu nu s : ℂ} (h : |mu.re|+|nu.re|<s.re) :
    (∫x:ℝ in Ioi 0,(x:ℂ)^(s-1)*BesselK.K mu x*BesselK.K nu x)=
      (2:ℂ)^(s-3)/Gamma s*
        Gamma ((s+mu+nu)/2)*Gamma ((s+mu-nu)/2)*
        Gamma ((s-mu+nu)/2)*Gamma ((s-mu-nu)/2) := by
  have hs : 0<s.re := lt_of_le_of_lt (add_nonneg (abs_nonneg _) (abs_nonneg _)) h
  have hh := integral_integral_swap (BesselKProductKernel.integrable h)
  simp_rw [BesselKProductKernel.integral_plane,BesselKProductKernel.integral_x hs] at hh
  rw [integral_const_mul,integral_mul_const,BesselKProductHyperbolic.integral h] at hh
  have hg : Gamma s≠0 := Complex.Gamma_ne_zero_of_re_pos hs
  have htwo : (2:ℂ)*(2:ℂ)^(-s)*(2:ℂ)^(s-1)*(2:ℂ)^(s-1)=4*(2:ℂ)^(s-3) := by
    calc
      _=(2:ℂ)^((1:ℂ)+(-s)+(s-1)+(s-1)) := by
        rw [Complex.cpow_add _ _ (by norm_num : (2:ℂ)≠0),
          Complex.cpow_add _ _ (by norm_num : (2:ℂ)≠0),
          Complex.cpow_add _ _ (by norm_num : (2:ℂ)≠0),Complex.cpow_one]
      _=(2:ℂ)^((2:ℂ)+(s-3)) := by congr 1; ring
      _=_ := by rw [Complex.cpow_add _ _ (by norm_num : (2:ℂ)≠0),Complex.cpow_ofNat]; norm_num
  have ha : (s+(mu+nu))/2=(s+mu+nu)/2 := by ring
  have hb : (s-(mu+nu))/2=(s-mu-nu)/2 := by ring
  have hc : (s+(mu-nu))/2=(s+mu-nu)/2 := by ring
  have hd : (s-(mu-nu))/2=(s-mu+nu)/2 := by ring
  rw [ha,hb,hc,hd] at hh
  apply mul_left_cancel₀ (by norm_num : (4:ℂ)≠0)
  rw [hh]
  field_simp
  linear_combination htwo * Gamma ((s+mu+nu)/2)*Gamma ((s+mu-nu)/2)*
    Gamma ((s-mu+nu)/2)*Gamma ((s-mu-nu)/2)

end DirichletWeylBound.BesselKProductMellin
