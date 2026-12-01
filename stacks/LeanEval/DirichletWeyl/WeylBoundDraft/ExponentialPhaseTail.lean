module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseTailJets
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseParameters

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DirichletWeylBound.ExponentialPhaseTail
open ExponentialPhaseBound ExponentialPhaseCoefficients ExponentialPhaseTailJets ExponentialPhaseParameters

def osc (R p s u : ℝ) : ℂ := Complex.exp ((I*(R : ℂ))*(phase p s u : ℂ))
def J (n : ℕ) (R p s : ℝ) (a : ℝ → ℂ) : ℂ := ∫ u : ℝ, osc R p s u*jet n p s a u

lemma continuous_osc (R p s : ℝ) : Continuous (osc R p s) := by
  have := (contDiff_phase p s).continuous
  unfold osc
  fun_prop

lemma norm_osc (R p s u : ℝ) : ‖osc R p s u‖ = 1 := by
  simpa only [osc,Complex.ofReal_mul,mul_assoc] using Complex.norm_exp_I_mul_ofReal (R*phase p s u)

lemma hasDerivAt_osc (R p s u : ℝ) :
    HasDerivAt (osc R p s) ((I*(R : ℂ))*((p*Real.exp u-s : ℝ) : ℂ)*osc R p s u) u := by
  convert (((hasDerivAt_phase p s u).ofReal_comp).const_mul (I*(R : ℂ))).cexp using 1
  · rfl
  · unfold osc
    ring

lemma integral_supported_eq_interval {f : ℝ → ℂ} {u₀ u₁ : ℝ} (hu : u₀ ≤ u₁)
    (hs : Function.support f ⊆ Icc u₀ u₁) :
    (∫ u : ℝ, f u) = ∫ u in u₀..u₁, f u := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc u₀ u₁)
    (fun u hu => not_not.mp (fun h => hu (hs h))),integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hu]

lemma support_osc_jet (n : ℕ) (R p s : ℝ) {a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hs : Function.support a ⊆ Icc u₀ u₁) :
    Function.support (fun u => osc R p s u*jet n p s a u) ⊆ Icc u₀ u₁ := by
  intro u hu
  exact support_jet_subset n p s hs (by intro h; exact hu (by simp only [h,mul_zero]))

lemma J_eq_outer_interval (n : ℕ) (R p s : ℝ) {a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hs : Function.support a ⊆ Icc u₀ u₁) :
    J n R p s a = ∫ u in (u₀-1)..(u₁+1), osc R p s u*jet n p s a u := by
  apply (intervalIntegral.integral_eq_integral_of_support_subset ?_).symm
  intro u hu
  have h := support_osc_jet n R p s hs hu
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

lemma J_recurrence (n : ℕ) (R p s : ℝ) {a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (ha : ContDiff ℝ ∞ a) (hs : Function.support a ⊆ Icc u₀ u₁)
    (hd : Icc u₀ u₁ ⊆ domain p s) : (I*(R : ℂ))*J n R p s a = -J (n+1) R p s a := by
  let g : ℝ → ℂ := fun u => invDeriv p s u*jet n p s a u
  let f' : ℝ → ℂ := fun u => (I*(R : ℂ))*((p*Real.exp u-s : ℝ) : ℂ)*osc R p s u
  have hg := contDiff_divided_jet n p s ha hs hd
  have hj := contDiff_jet (n+1) p s ha hs hd
  have hf' : Continuous f' := by
    have := continuous_osc R p s
    dsimp [f']
    fun_prop
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hg.continuous.continuousOn (continuous_osc R p s).continuousOn
    (fun u _ => hasDerivAt_divided_jet n p s ha hs hd u) (fun u _ => hasDerivAt_osc R p s u)
    (hj.continuous.intervalIntegrable _ _) (hf'.intervalIntegrable _ _) (a := u₀-1) (b := u₁+1)
  have he (u : ℝ) : g u*f' u = (I*(R : ℂ))*(osc R p s u*jet n p s a u) := by
    by_cases hz : jet n p s a u = 0
    · simp only [g,f',hz,mul_zero,zero_mul]
    · have hn := denominator_ne_zero (hd (support_jet_subset n p s hs hz))
      dsimp [g,f',invDeriv]
      field_simp
  have hz (u : ℝ) (hu : u ∉ Icc u₀ u₁) : g u = 0 := by
    have h : jet n p s a u = 0 := not_not.mp (fun hn => hu (support_jet_subset n p s hs hn))
    simp only [g,h,mul_zero]
  have hz₀ := hz (u₀-1) (by intro h; linarith [h.1])
  have hz₁ := hz (u₁+1) (by intro h; linarith [h.2])
  change (∫ u in (u₀-1)..(u₁+1), g u*f' u) =
    g (u₁+1)*osc R p s (u₁+1)-g (u₀-1)*osc R p s (u₀-1)-
      ∫ u in (u₀-1)..(u₁+1), jet (n+1) p s a u*osc R p s u at hi
  simp_rw [he] at hi
  rw [intervalIntegral.integral_const_mul,hz₀,hz₁,zero_mul,zero_mul,sub_self,zero_sub] at hi
  rw [J_eq_outer_interval n R p s hs,J_eq_outer_interval (n+1) R p s hs]
  exact hi.trans (congrArg Neg.neg (intervalIntegral.integral_congr (fun u _ => mul_comm _ _)))

lemma norm_J (n : ℕ) {R : ℝ} (hR : 0 < R) (p s : ℝ) {a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (ha : ContDiff ℝ ∞ a) (hs : Function.support a ⊆ Icc u₀ u₁)
    (hd : Icc u₀ u₁ ⊆ domain p s) : R^n*‖J 0 R p s a‖ = ‖J n R p s a‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := congrArg norm (J_recurrence n R p s ha hs hd)
    simp only [norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,norm_neg] at he
    calc
      _ = R*(R^n*‖J 0 R p s a‖) := by rw [pow_succ]; ring
      _ = R*‖J n R p s a‖ := by rw [ih]
      _ = _ := he

lemma F_eq_J {P t R : ℝ} (hR : R ≠ 0) (a : ℝ → ℂ) : F P t a = J 0 R (P/R) (t/R) a := by
  unfold F J
  apply integral_congr_ae
  filter_upwards [] with u
  have he : (I*(R : ℂ))*(phase (P/R) (t/R) u : ℂ) = I*(phase P t u : ℂ) := by
    unfold phase
    push_cast
    have hRc := Complex.ofReal_ne_zero.mpr hR
    field_simp
  rw [osc,he]
  rfl

/-- Rapid tails outside a buffered stationary interval, from exactly N amplitude derivatives. -/
theorem exists_tail_bound (N : ℕ) {u₀ u₁ : ℝ} (hu : u₀ < u₁) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ → ℂ, ContDiff ℝ ∞ a → Function.support a ⊆ Icc u₀ u₁ →
    ∀ P t B : ℝ, 1 ≤ P → 0 ≤ B →
      (∀ j ≤ N, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j a u‖ ≤ B) →
      (t ≤ P*Real.exp u₀/2 ∨ 2*P*Real.exp u₁ ≤ t) →
      ‖F P t a‖ ≤ C*B*(1+P+|t|)^(-(N : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_jet_deriv_bound N 0 u₁ (gapConstant_pos u₀ u₁)
  refine ⟨C*(u₁-u₀),by positivity,?_⟩
  intro a ha hs P t B hP hB haB ht
  have hR := size_pos (t := t) hP
  have hp := normalized_parameter (t := t) hP
  have hd : Icc u₀ u₁ ⊆ domain (P/size P t) (t/size P t) := by
    intro u hu'
    exact abs_pos.mp ((gapConstant_pos u₀ u₁).trans_le (normalized_gap hP hu' ht))
  have hJ : ‖J N (size P t) (P/size P t) (t/size P t) a‖ ≤ (C*B)*(u₁-u₀) := by
    rw [J,integral_supported_eq_interval hu.le (support_osc_jet N (size P t) _ _ hs)]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
      (by rw [abs_of_pos (sub_pos.mpr hu)])
    intro u hu'
    rw [norm_mul,norm_osc,one_mul]
    have huI : u ∈ Icc u₀ u₁ := by simpa only [uIcc_of_le hu.le] using uIoc_subset_uIcc hu'
    simpa only [iteratedDeriv_zero,add_zero] using hb _ _ hp a ha B hB u huI.2 (normalized_gap hP huI ht)
      (fun j hj => haB j (by simpa using hj) u huI)
  rw [← norm_J N hR _ _ ha hs hd,← F_eq_J hR.ne' a] at hJ
  have h := (le_div_iff₀ (pow_pos hR N)).mpr (by simpa only [mul_comm (size P t ^ N)] using hJ)
  apply h.trans_eq
  rw [Real.rpow_neg (by unfold size at hR; exact hR.le),Real.rpow_natCast]
  unfold size
  ring

end DirichletWeylBound.ExponentialPhaseTail
