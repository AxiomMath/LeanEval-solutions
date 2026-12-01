module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanEval.DirichletWeyl.WeylBoundDraft.ContinuousVanDerCorput

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ExponentialPhaseBound
open Complex Set MeasureTheory Filter
open scoped Topology ContDiff

def phase (P t u : ℝ) : ℝ := P*Real.exp u-t*u

def F (P t : ℝ) (a : ℝ → ℂ) : ℂ := ∫ u : ℝ, Complex.exp (I*(phase P t u : ℂ))*a u

lemma contDiff_phase (P t : ℝ) : ContDiff ℝ ∞ (phase P t) := by
  unfold phase
  fun_prop

lemma hasDerivAt_phase (P t u : ℝ) : HasDerivAt (phase P t) (P*Real.exp u-t) u := by
  change HasDerivAt (fun v : ℝ => P*Real.exp v-t*v) (P*Real.exp u-t) u
  have h : HasDerivAt (fun v : ℝ => P*Real.exp v-t*v) (P*Real.exp u-t*1) u :=
    ((Real.hasDerivAt_exp u).const_mul P).sub ((hasDerivAt_id' u).const_mul t)
  rwa [mul_one] at h

lemma deriv_phase (P t : ℝ) : deriv (phase P t) = fun u => P*Real.exp u-t :=
  funext (fun u => (hasDerivAt_phase P t u).deriv)

lemma second_deriv_phase (P t u : ℝ) : iteratedDeriv 2 (phase P t) u = P*Real.exp u := by
  rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ',deriv_phase,iteratedDeriv_one]
  exact (((Real.hasDerivAt_exp u).const_mul P).sub_const t).deriv

lemma continuous_integrand (P t : ℝ) {a : ℝ → ℂ} (ha : Continuous a) :
    Continuous (fun u : ℝ => Complex.exp (I*(phase P t u : ℂ))*a u) := by
  have := (contDiff_phase P t).continuous
  fun_prop

lemma integrable_integrand (P t : ℝ) {a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (ha : Continuous a) (hs : Function.support a ⊆ Icc u₀ u₁) :
    Integrable (fun u : ℝ => Complex.exp (I*(phase P t u : ℂ))*a u) :=
  (continuous_integrand P t ha).integrable_of_hasCompactSupport
    ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).mul_left)

lemma F_eq_interval (P t : ℝ) {a : ℝ → ℂ} {u₀ u₁ : ℝ} (hu : u₀ ≤ u₁)
    (hs : Function.support a ⊆ Icc u₀ u₁) :
    F P t a = ∫ u in u₀..u₁, Complex.exp ((phase P t u : ℂ)*I)*a u := by
  rw [F,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc u₀ u₁) (fun u hu => by
    rw [show a u = 0 from not_not.mp (fun h => hu (hs h)),mul_zero]),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu]
  apply intervalIntegral.integral_congr
  intro u _
  change Complex.exp (I*(phase P t u : ℂ))*a u = _
  rw [mul_comm I]

lemma amplitude_variation_le {a : ℝ → ℂ} {u₀ u₁ B : ℝ} (hu : u₀ < u₁)
    (ha : ContDiff ℝ ∞ a) (_hB : 0 ≤ B)
    (hb : ∀ u ∈ Icc u₀ u₁, ‖a u‖ ≤ B ∧ ‖deriv a u‖ ≤ B) :
    ‖a u₁‖+|∫ u in u₀..u₁, ‖derivWithin a (uIcc u₀ u₁) u‖| ≤ (1+(u₁-u₀))*B := by
  have hi : |∫ u in u₀..u₁, ‖derivWithin a (uIcc u₀ u₁) u‖| ≤ B*(u₁-u₀) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (a := u₀) (b := u₁)
      (f := fun u => ‖derivWithin a (uIcc u₀ u₁) u‖) (fun u hu' => by
        rw [(ha.differentiable (by simp)).differentiableAt.derivWithin
          (uniqueDiffOn_uIcc hu.ne u (uIoc_subset_uIcc hu'))]
        simpa only [norm_norm] using (hb u (by simpa only [uIcc_of_le hu.le] using uIoc_subset_uIcc hu')).2)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.le)] using h
  have hb₁ := (hb u₁ ⟨hu.le,le_rfl⟩).1
  nlinarith

/-- Uniform stationary bound for the genuine exponential/logarithmic phase. -/
theorem exists_sqrt_bound {u₀ u₁ : ℝ} (hu : u₀ < u₁) : ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℝ → ℂ), ContDiff ℝ ∞ a → Function.support a ⊆ Icc u₀ u₁ →
    ∀ P t B : ℝ, 1 ≤ P → 0 ≤ B →
      (∀ u ∈ Icc u₀ u₁, ‖a u‖ ≤ B ∧ ‖deriv a u‖ ≤ B) →
      ‖F P t a‖ ≤ C*B*P^(-1/2 : ℝ) := by
  refine ⟨8*(Real.exp u₀)^(-1/2 : ℝ)*(1+(u₁-u₀)),by positivity,?_⟩
  intro a ha hs P t B hP hB hb
  have hP0 : 0 < P := by linarith
  have hφ : ContDiffOn ℝ (2 : ℕ) (phase P t) (uIcc u₀ u₁) :=
    ((contDiff_phase P t).of_le (by simp)).contDiffOn
  have hψ : ContDiffOn ℝ (1 : ℕ) a (uIcc u₀ u₁) := (ha.of_le (by simp)).contDiffOn
  have hd : ∀ u ∈ uIcc u₀ u₁, P*Real.exp u₀ ≤ |iteratedDerivWithin 2 (phase P t) (uIcc u₀ u₁) u| := by
    intro u hu'
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hu.ne)
      (((contDiff_phase P t).of_le (by simp)).contDiffAt) hu',second_deriv_phase,
      abs_of_pos (mul_pos hP0 (Real.exp_pos u))]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hP0.le
    exact (show u ∈ Icc u₀ u₁ by simpa only [uIcc_of_le hu.le] using hu').1
  have h := ContinuousVanDerCorput.norm_integral_exp_mul_I_le_of_order_ge_two
    (by norm_num : 2 ≤ (2 : ℕ)) hφ hψ hd (mul_pos hP0 (Real.exp_pos u₀))
  rw [F_eq_interval P t hu.le hs]
  simp only [smul_eq_mul,ContinuousVanDerCorput.VanDerCorput.c,Nat.cast_ofNat] at h
  norm_num only [Nat.reduceSub,Nat.reducePow,Nat.cast_ofNat] at h
  rw [show (-(1/2) : ℝ) = -1/2 by ring] at h
  calc
    _ ≤ 8*(P*Real.exp u₀)^(-1/2 : ℝ)*((1+(u₁-u₀))*B) :=
      h.trans (mul_le_mul_of_nonneg_left (amplitude_variation_le hu ha hB hb) (by positivity : 0 ≤ 8*(P*Real.exp u₀)^(-1/2 : ℝ)))
    _ = _ := by rw [Real.mul_rpow hP0.le (Real.exp_pos u₀).le]; ring

end DirichletWeylBound.ExponentialPhaseBound
