module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LegendreFirstOrderSystem
public import LeanEval.DirichletWeyl.WeylBoundDraft.LegendreODEGrowth

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LegendreODEProfiles
open Complex LegendreFirstOrderSystem
open scoped ContDiff

/-- Actual global Legendre solution with arbitrary complex initial data. -/
def profile (L : ℝ) (x y : ℂ) (s : ℝ) : ℂ := (solution L x y s).1

lemma smooth (L : ℝ) (x y : ℂ) : ContDiff ℝ ∞ (profile L x y) :=
  (smooth_solution L x y).fst

lemma hasDerivAt_profile (L : ℝ) (x y : ℂ) (s : ℝ) :
    HasDerivAt (profile L x y) (solution L x y s).2 s := by
  have H := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_solution L x y s)
  simpa only [profile,apply_field,ContinuousLinearMap.coe_fst',Function.comp_def] using! H

lemma deriv_profile (L : ℝ) (x y : ℂ) : deriv (profile L x y)=fun s=>(solution L x y s).2 :=
  funext (fun s=>(hasDerivAt_profile L x y s).deriv)

lemma initial (L : ℝ) (x y : ℂ) : profile L x y 0=x ∧ deriv (profile L x y) 0=y := by
  constructor
  · exact congrArg Prod.fst (initial_solution L x y)
  · rw [deriv_profile]
    exact congrArg Prod.snd (initial_solution L x y)

lemma ode (L : ℝ) (x y : ℂ) (s : ℝ) :
    ((1+s^2:ℝ):ℂ)*deriv (deriv (profile L x y)) s+
      (2*s:ℂ)*deriv (profile L x y) s+(L:ℂ)*profile L x y s=0 := by
  have H := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_solution L x y s)
  simp only [apply_field,ContinuousLinearMap.coe_snd',Function.comp_def] at H
  rw [deriv_profile,H.deriv]
  simp only [profile,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hn : (1+(s:ℂ)^2)≠0 := by
    have H : (1+s^2:ℝ)≠0 := by positivity
    simpa only [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow] using Complex.ofReal_ne_zero.mpr H
  field_simp
  ring

/-- Canonical even initial profile, obtained from actual global Volterra integrals. -/
def U (L : ℝ) : ℝ→ℂ := profile L 1 0

/-- Canonical odd initial profile, obtained from actual global Volterra integrals. -/
def V (L : ℝ) : ℝ→ℂ := profile L 0 1

lemma U_initial (L : ℝ) : U L 0=1 ∧ deriv (U L) 0=0 := initial L 1 0
lemma V_initial (L : ℝ) : V L 0=0 ∧ deriv (V L) 0=1 := initial L 0 1
lemma U_smooth (L : ℝ) : ContDiff ℝ ∞ (U L) := smooth L 1 0
lemma V_smooth (L : ℝ) : ContDiff ℝ ∞ (V L) := smooth L 0 1
lemma U_ode (L s : ℝ) : ((1+s^2:ℝ):ℂ)*deriv (deriv (U L)) s+(2*s:ℂ)*deriv (U L) s+(L:ℂ)*U L s=0 := ode L 1 0 s
lemma V_ode (L s : ℝ) : ((1+s^2:ℝ):ℂ)*deriv (deriv (V L)) s+(2*s:ℂ)*deriv (V L) s+(L:ℂ)*V L s=0 := ode L 0 1 s

lemma U_bound (L s : ℝ) : ‖(U L s,deriv (U L) s)‖≤Real.exp ((2+|L|)*|s|) := by
  simpa only [(U_initial L).1,(U_initial L).2,Prod.norm_def,norm_one,norm_zero,max_eq_left zero_le_one,one_mul]
    using LegendreODEGrowth.bound (U_smooth L) L (U_ode L) s

lemma V_bound (L s : ℝ) : ‖(V L s,deriv (V L) s)‖≤Real.exp ((2+|L|)*|s|) := by
  simpa only [(V_initial L).1,(V_initial L).2,Prod.norm_def,norm_one,norm_zero,max_eq_right zero_le_one,one_mul]
    using LegendreODEGrowth.bound (V_smooth L) L (V_ode L) s

end DirichletWeylBound.LegendreODEProfiles
