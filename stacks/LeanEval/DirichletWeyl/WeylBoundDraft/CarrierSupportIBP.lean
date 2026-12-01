module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPartialIBP
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DirichletWeylBound.CarrierSupportIBP
open CompactPartialIBP

/-- Genuine integration by parts requiring the reciprocal identity only on the closed amplitude support. Boundary values vanish outside the compact support. -/
theorem J_recurrence (n : ℕ) (R Λ : ℝ) {φ : ℝ → ℝ} {w a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (ha : ContDiff ℝ ∞ a)
    (hs : Function.support a ⊆ Icc u₀ u₁)
    (hd : ∀ u ∈ tsupport a, w u*((deriv φ u : ℝ) : ℂ)=(Λ : ℂ)) :
    (I*((R*Λ : ℝ) : ℂ))*J n R φ w a = -J (n+1) R φ w a := by
  let g : ℝ → ℂ := fun u => w u*jet n w a u
  let f' : ℝ → ℂ := fun u => (I*(R : ℂ))*((deriv φ u : ℝ) : ℂ)*osc R φ u
  have hg := hw.mul (contDiff_jet n hw ha)
  have hj := contDiff_jet (n+1) hw ha
  have hf' : Continuous f' := by
    have := (contDiff_infty_iff_deriv.mp hφ).2.continuous
    have := continuous_osc R hφ.continuous
    dsimp [f']
    fun_prop
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hg.continuous.continuousOn (continuous_osc R hφ.continuous).continuousOn
    (fun u _ => (hg.differentiable (by simp) u).hasDerivAt)
    (fun u _ => hasDerivAt_osc R ((hφ.differentiable (by simp) u).hasDerivAt))
    (hj.continuous.intervalIntegrable _ _) (hf'.intervalIntegrable _ _) (a := u₀-1) (b := u₁+1)
  have he (u : ℝ) : g u*f' u = (I*((R*Λ : ℝ) : ℂ))*(osc R φ u*jet n w a u) := by
    by_cases hz : jet n w a u=0
    · simp only [g,f',hz,mul_zero,zero_mul]
    · have hh := hd u (tsupport_jet_subset n w a (subset_closure hz))
      dsimp [g,f']
      push_cast
      linear_combination (I*(R : ℂ)*osc R φ u*jet n w a u)*hh
  have hz (u : ℝ) (hu : u ∉ Icc u₀ u₁) : g u=0 := by
    have h : jet n w a u=0 := not_not.mp (fun hn => hu (support_jet_subset n w hs hn))
    simp only [g,h,mul_zero]
  have hz₀ := hz (u₀-1) (by intro h; linarith [h.1])
  have hz₁ := hz (u₁+1) (by intro h; linarith [h.2])
  change (∫ u in (u₀-1)..(u₁+1), g u*f' u) =
    g (u₁+1)*osc R φ (u₁+1)-g (u₀-1)*osc R φ (u₀-1)-
      ∫ u in (u₀-1)..(u₁+1), jet (n+1) w a u*osc R φ u at hi
  simp_rw [he] at hi
  rw [intervalIntegral.integral_const_mul,hz₀,hz₁,zero_mul,zero_mul,sub_self,zero_sub] at hi
  rw [J_eq_outer_interval n R φ w hs,J_eq_outer_interval (n+1) R φ w hs]
  exact hi.trans (congrArg Neg.neg (intervalIntegral.integral_congr (fun u _ => mul_comm _ _)))

lemma norm_J (n : ℕ) (R Λ : ℝ) {φ : ℝ → ℝ} {w a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (ha : ContDiff ℝ ∞ a)
    (hs : Function.support a ⊆ Icc u₀ u₁)
    (hd : ∀ u ∈ tsupport a, w u*((deriv φ u : ℝ) : ℂ)=(Λ : ℂ)) :
    |R*Λ|^n*‖J 0 R φ w a‖=‖J n R φ w a‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := congrArg norm (J_recurrence n R Λ hφ hw ha hs hd)
    simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg] at he
    calc
      _ = |R*Λ| *(|R*Λ|^n*‖J 0 R φ w a‖) := by rw [pow_succ]; ring
      _ = |R*Λ| *‖J n R φ w a‖ := by rw [ih]
      _ = _ := by simpa only [abs_mul] using he

/-- Explicit L1 remainder after n genuine integrations by parts. -/
theorem norm_integral_le_L1 (n : ℕ) (R Λ : ℝ) {φ : ℝ → ℝ} {w a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (ha : ContDiff ℝ ∞ a)
    (hs : Function.support a ⊆ Icc u₀ u₁)
    (hd : ∀ u ∈ tsupport a, w u*((deriv φ u : ℝ) : ℂ)=(Λ : ℂ)) (hR : R*Λ≠0) :
    ‖J 0 R φ w a‖ ≤ (∫ u : ℝ, ‖jet n w a u‖)/|R*Λ|^n := by
  apply (le_div_iff₀ (pow_pos (abs_pos.mpr hR) n)).mpr
  rw [mul_comm, norm_J n R Λ hφ hw ha hs hd]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with u
  rw [norm_mul,norm_osc,one_mul]

/-- Quantitative compact-amplitude bound from finitely many actual derivatives. -/
theorem norm_integral_le (n : ℕ) (R Λ D B : ℝ) {φ : ℝ → ℝ} {w a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hu : u₀ ≤ u₁) (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (ha : ContDiff ℝ ∞ a)
    (hs : Function.support a ⊆ Icc u₀ u₁) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hwB : ∀ j ≤ n, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j w u‖ ≤ D)
    (haB : ∀ j ≤ n, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j a u‖ ≤ B)
    (hd : ∀ u ∈ tsupport a, w u*((deriv φ u : ℝ) : ℂ)=(Λ : ℂ)) (hR : R*Λ≠0) :
    ‖J 0 R φ w a‖ ≤ ((u₁-u₀+2)*jetConstant n 0 D*B)/|R*Λ|^n := by
  have hj : ‖J n R φ w a‖ ≤ (jetConstant n 0 D*B)*(u₁-u₀+2) := by
    rw [J_eq_outer_interval n R φ w hs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := jetConstant n 0 D*B) ?_).trans_eq
      (by rw [abs_of_nonneg (by linarith : 0≤u₁+1-(u₀-1))]; ring)
    intro u _
    rw [norm_mul,norm_osc,one_mul]
    by_cases hu' : u ∈ Icc u₀ u₁
    · simpa only [iteratedDeriv_zero] using jet_deriv_bound n 0 hw ha hD hB u
        (fun j hj => hwB j (by simpa using hj) u hu')
        (fun j hj => haB j (by simpa using hj) u hu')
    · have hz : jet n w a u=0 := not_not.mp (fun h => hu' (support_jet_subset n w hs h))
      rw [hz,norm_zero]
      exact mul_nonneg (jetConstant_nonneg n 0 hD) hB
  apply (le_div_iff₀ (pow_pos (abs_pos.mpr hR) n)).mpr
  rw [mul_comm,norm_J n R Λ hφ hw ha hs hd]
  exact hj.trans_eq (by ring)

end DirichletWeylBound.CarrierSupportIBP
