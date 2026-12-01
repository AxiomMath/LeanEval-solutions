module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DirichletWeylBound.CompactPartialIBP

/-- Repeated integration-by-parts amplitude, with a genuine derivative at each step. -/
def jet : ℕ → (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℂ
  | 0, _, a => a
  | n+1, w, a => deriv (fun u => w u*jet n w a u)

lemma contDiff_jet (n : ℕ) {w a : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (jet n w a) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact (contDiff_infty_iff_deriv.mp (hw.mul ih)).2

lemma tsupport_jet_subset (n : ℕ) (w a : ℝ → ℂ) : tsupport (jet n w a) ⊆ tsupport a := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact tsupport_deriv_subset.trans (tsupport_mul_subset_right.trans ih)

lemma support_jet_subset (n : ℕ) (w : ℝ → ℂ) {a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hs : Function.support a ⊆ Icc u₀ u₁) : Function.support (jet n w a) ⊆ Icc u₀ u₁ :=
  subset_closure.trans ((tsupport_jet_subset n w a).trans (closure_minimal hs isClosed_Icc))

lemma norm_iteratedDeriv_mul_le {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (u : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (fun u => f u*g u) u‖ ≤ ∑ i ∈ Finset.range (n+1),
      (n.choose i : ℝ)*‖iteratedDeriv i f u‖*‖iteratedDeriv (n-i) g u‖ := by
  simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
    norm_iteratedFDeriv_mul_le hf hg u (n := n) (by simp)

/-- A finite derivative constant depending only on the order and the coefficient bound. -/
def jetConstant : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | n+1, k, D => ∑ i ∈ Finset.range (k+2), ((k+1).choose i : ℝ)*D*jetConstant n (k+1-i) D

lemma jetConstant_nonneg (n k : ℕ) {D : ℝ} (hD : 0 ≤ D) : 0 ≤ jetConstant n k D := by
  induction n generalizing k with
  | zero => norm_num [jetConstant]
  | succ n ih => exact Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (ih _))

/-- Only the first n+k actual derivatives of the amplitude and reciprocal coefficient occur. -/
theorem jet_deriv_bound (n k : ℕ) {w a : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (ha : ContDiff ℝ ∞ a)
    {D B : ℝ} (hD : 0 ≤ D) (_hB : 0 ≤ B) (u : ℝ)
    (hwB : ∀ j ≤ n+k, ‖iteratedDeriv j w u‖ ≤ D)
    (haB : ∀ j ≤ n+k, ‖iteratedDeriv j a u‖ ≤ B) :
    ‖iteratedDeriv k (jet n w a) u‖ ≤ jetConstant n k D*B := by
  induction n generalizing k with
  | zero => simpa only [jet,jetConstant,one_mul] using haB k (by omega)
  | succ n ih =>
    change ‖iteratedDeriv k (deriv (fun v => w v*jet n w a v)) u‖ ≤ _
    rw [← iteratedDeriv_succ']
    apply (norm_iteratedDeriv_mul_le hw (contDiff_jet n hw ha) u (k+1)).trans
    rw [jetConstant,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ k+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hh := ih (k+1-i) (fun j hj => hwB j (by omega)) (fun j hj => haB j (by omega))
    calc
      _ ≤ ((k+1).choose i : ℝ)*D*(jetConstant n (k+1-i) D*B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hwB i (by omega)) (by positivity)) hh
          (norm_nonneg _) (by positivity)
      _ = _ := by ring

def osc (R : ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℂ := exp ((I*(R : ℂ))*(φ u : ℂ))
def J (n : ℕ) (R : ℝ) (φ : ℝ → ℝ) (w a : ℝ → ℂ) : ℂ :=
  ∫ u : ℝ, osc R φ u*jet n w a u

lemma norm_osc (R : ℝ) (φ : ℝ → ℝ) (u : ℝ) : ‖osc R φ u‖=1 := by
  simpa only [osc,Complex.ofReal_mul,mul_assoc] using Complex.norm_exp_I_mul_ofReal (R*φ u)

lemma continuous_osc (R : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) : Continuous (osc R φ) := by
  unfold osc
  fun_prop

lemma hasDerivAt_osc (R : ℝ) {φ : ℝ → ℝ} {u d : ℝ} (hφ : HasDerivAt φ d u) :
    HasDerivAt (osc R φ) ((I*(R : ℂ))*(d : ℂ)*osc R φ u) u := by
  convert (hφ.ofReal_comp.const_mul (I*(R : ℂ))).cexp using 1
  · rfl
  · unfold osc
    ring

lemma support_osc_jet (n : ℕ) (R : ℝ) (φ : ℝ → ℝ) (w : ℝ → ℂ) {a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hs : Function.support a ⊆ Icc u₀ u₁) :
    Function.support (fun u => osc R φ u*jet n w a u) ⊆ Icc u₀ u₁ := by
  intro u hu
  exact support_jet_subset n w hs (by intro h; exact hu (by simp only [h,mul_zero]))

lemma J_eq_outer_interval (n : ℕ) (R : ℝ) (φ : ℝ → ℝ) (w : ℝ → ℂ) {a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hs : Function.support a ⊆ Icc u₀ u₁) :
    J n R φ w a = ∫ u in (u₀-1)..(u₁+1), osc R φ u*jet n w a u := by
  apply (intervalIntegral.integral_eq_integral_of_support_subset ?_).symm
  intro u hu
  have h := support_osc_jet n R φ w hs hu
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

/-- Actual integration by parts; the reciprocal-slope identity is needed only on amplitude support. -/
theorem J_recurrence (n : ℕ) (R Λ : ℝ) {φ : ℝ → ℝ} {w a : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hw : ContDiff ℝ ∞ w) (ha : ContDiff ℝ ∞ a)
    (hs : Function.support a ⊆ Icc u₀ u₁)
    (hd : ∀ u ∈ Icc u₀ u₁, w u*((deriv φ u : ℝ) : ℂ)=(Λ : ℂ)) :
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
    · have hh := hd u (support_jet_subset n w hs hz)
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
    (hd : ∀ u ∈ Icc u₀ u₁, w u*((deriv φ u : ℝ) : ℂ)=(Λ : ℂ)) :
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
    (hd : ∀ u ∈ Icc u₀ u₁, w u*((deriv φ u : ℝ) : ℂ)=(Λ : ℂ)) (hR : R*Λ≠0) :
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
    (hd : ∀ u ∈ Icc u₀ u₁, w u*((deriv φ u : ℝ) : ℂ)=(Λ : ℂ)) (hR : R*Λ≠0) :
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

end DirichletWeylBound.CompactPartialIBP
