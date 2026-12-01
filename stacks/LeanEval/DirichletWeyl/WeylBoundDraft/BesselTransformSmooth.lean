module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusBesselTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.MinusBesselTransform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselTransformSmooth

open Complex MeasureTheory Set Filter Finset
open scoped Topology ContDiff

noncomputable def falling (ν : ℂ) (k : ℕ) : ℂ := ∏ j ∈ range k, (ν - (j : ℂ))

noncomputable def jPrefactor (ν : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  falling ν k * (((x / 2 : ℝ) : ℂ) ^ (ν - (k : ℂ))) /
    ((2 : ℂ) ^ k * ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2)))

noncomputable def poissonJet (ν : ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  ∫ u in Ioo (-1 : ℝ) 1, (I * (u : ℂ)) ^ k * BesselJ.integrand ν x u

lemma falling_zero (ν : ℂ) : falling ν 0 = 1 := by simp [falling]

lemma falling_succ (ν : ℂ) (k : ℕ) : falling ν (k + 1) = falling ν k * (ν - (k : ℂ)) := by
  simp [falling, prod_range_succ]

lemma jPrefactor_zero (ν : ℂ) : jPrefactor ν 0 = BesselJ.normalization ν := by
  funext x
  simp [jPrefactor, falling_zero, BesselJ.normalization]

lemma poissonJet_zero (ν : ℂ) : poissonJet ν 0 = BesselJ.poissonIntegral ν := by
  funext x
  simp only [poissonJet, pow_zero, one_mul, BesselJ.poissonIntegral]

lemma hasDerivAt_jPrefactor (ν : ℂ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (jPrefactor ν k) (jPrefactor ν (k + 1) x) x := by
  have hp := ((hasDerivAt_id (x : ℂ)).div_const 2).cpow_const
    (c := ν - (k : ℂ)) (by simpa only [id_eq, Complex.ofReal_div, Complex.ofReal_ofNat] using
      Complex.ofReal_mem_slitPlane.mpr (show 0 < x / 2 by positivity))
  have hd := ((hp.const_mul (falling ν k)).div_const
    ((2 : ℂ) ^ k * ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (ν + 1 / 2)))).comp_ofReal
  convert hd using 1
  · funext y
    simp only [jPrefactor, id_eq, Complex.ofReal_div, Complex.ofReal_ofNat]
  · simp only [jPrefactor, falling_succ, Nat.cast_add, Nat.cast_one, pow_succ, id_eq,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [show ν - ((k : ℂ) + 1) = ν - (k : ℂ) - 1 by ring]
    ring

lemma norm_poissonJet_integrand_le (ν : ℂ) (k : ℕ) (x : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ‖(I * (u : ℂ)) ^ k * BesselJ.integrand ν x u‖ ≤ ‖BesselJ.weight ν u‖ := by
  rw [norm_mul, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    BesselJ.norm_integrand]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg u) (abs_le.mpr ⟨hu.1.le, hu.2.le⟩))

lemma integrable_poissonJet_integrand {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (k : ℕ) (x : ℝ) :
    IntegrableOn (fun u : ℝ => (I * (u : ℂ)) ^ k * BesselJ.integrand ν x u) (Ioo (-1) 1) := by
  apply (BesselJ.integrable_weight hν).norm.mono'
    ((by fun_prop : Continuous (fun u : ℝ => (I * (u : ℂ)) ^ k)).aestronglyMeasurable.mul
      (BesselJ.integrable_integrand hν x).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact norm_poissonJet_integrand_le ν k x hu

lemma hasDerivAt_poissonJet {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (k : ℕ) (x : ℝ) :
    HasDerivAt (poissonJet ν k) (poissonJet ν (k + 1) x) x := by
  have hd (y u : ℝ) : HasDerivAt (fun y : ℝ => (I * (u : ℂ)) ^ k * BesselJ.integrand ν y u)
      ((I * (u : ℂ)) ^ (k + 1) * BesselJ.integrand ν y u) y := by
    refine ((BesselJ.hasDerivAt_integrand_x ν y u).const_mul ((I * (u : ℂ)) ^ k)).congr_deriv ?_
    ring
  have hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun u : ℝ => (I * (u : ℂ)) ^ k * BesselJ.integrand ν y u)
      (volume.restrict (Ioo (-1 : ℝ) 1)) := Eventually.of_forall fun y =>
    (integrable_poissonJet_integrand hν k y).aestronglyMeasurable
  have hb : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioo (-1 : ℝ) 1), ∀ y ∈ (univ : Set ℝ),
      ‖(I * (u : ℂ)) ^ (k + 1) * BesselJ.integrand ν y u‖ ≤ ‖BesselJ.weight ν u‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact fun y _ => norm_poissonJet_integrand_le ν (k + 1) y hu
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) (by simp) hm
    (integrable_poissonJet_integrand hν k x)
    (integrable_poissonJet_integrand hν (k + 1) x).aestronglyMeasurable hb
    (BesselJ.integrable_weight hν).norm (Eventually.of_forall fun u y _ => hd y u)).2

lemma contDiffOn_sequence (F : ℕ → ℝ → ℂ)
    (hd : ∀ k x, 0 < x → HasDerivAt (F k) (F (k + 1) x) x) (n k : ℕ) :
    ContDiffOn ℝ n (F k) (Ioi 0) := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hd k x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hd k x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih (k + 1)).congr fun x hx => (hd k x hx).deriv

lemma iteratedDeriv_sequence (F : ℕ → ℝ → ℂ)
    (hd : ∀ k x, 0 < x → HasDerivAt (F k) (F (k + 1) x) x) (k : ℕ)
    {x : ℝ} (hx : 0 < x) : iteratedDeriv k (F 0) x = F k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have heq : iteratedDeriv k (F 0) =ᶠ[𝓝 x] F k := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih hy
    rw [iteratedDeriv_succ, heq.deriv_eq]
    exact (hd k x hx).deriv

lemma iteratedDeriv_normalization (ν : ℂ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (BesselJ.normalization ν) x = jPrefactor ν k x := by
  rw [← jPrefactor_zero]
  exact iteratedDeriv_sequence (jPrefactor ν) (fun k x hx => hasDerivAt_jPrefactor ν k hx) k hx

lemma iteratedDeriv_poissonIntegral {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (k : ℕ)
    {x : ℝ} (hx : 0 < x) : iteratedDeriv k (BesselJ.poissonIntegral ν) x = poissonJet ν k x := by
  rw [← poissonJet_zero]
  exact iteratedDeriv_sequence (poissonJet ν) (fun k x _ => hasDerivAt_poissonJet hν k x) k hx

/-- Exact all-order derivative formula from the actual Poisson integral and normalization. -/
theorem iteratedDeriv_J_eq {ν : ℂ} (hν : -(1 / 2 : ℝ) < ν.re) (k : ℕ)
    {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (BesselJ.J ν) x = ∑ j ∈ range (k + 1),
      (k.choose j : ℂ) * jPrefactor ν j x * poissonJet ν (k - j) x := by
  have hn : ContDiffAt ℝ k (BesselJ.normalization ν) x := by
    rw [← jPrefactor_zero]
    exact (contDiffOn_sequence (jPrefactor ν) (fun k x hx => hasDerivAt_jPrefactor ν k hx) k 0).contDiffAt
      (Ioi_mem_nhds hx)
  have hp : ContDiffAt ℝ k (BesselJ.poissonIntegral ν) x := by
    rw [← poissonJet_zero]
    exact (contDiffOn_sequence (poissonJet ν) (fun k x _ => hasDerivAt_poissonJet hν k x) k 0).contDiffAt
      (Ioi_mem_nhds hx)
  have hj : BesselJ.J ν = BesselJ.normalization ν * BesselJ.poissonIntegral ν := rfl
  rw [hj, iteratedDeriv_mul hn hp]
  simp_rw [iteratedDeriv_normalization ν _ hx, iteratedDeriv_poissonIntegral hν _ hx]

lemma norm_falling_imaginary_le (τ : ℝ) (k : ℕ) :
    ‖falling (I * (τ : ℂ)) k‖ ≤ (k.factorial : ℝ) * (1 + |τ|) ^ k := by
  induction k with
  | zero => simp [falling_zero]
  | succ k ih =>
    rw [falling_succ, norm_mul]
    have hb : ‖I * (τ : ℂ) - (k : ℂ)‖ ≤ ((k : ℝ) + 1) * (1 + |τ|) := by
      have h := norm_sub_le (I * (τ : ℂ)) (k : ℂ)
      simp only [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast] at h
      nlinarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg τ]
    calc
      _ ≤ ((k.factorial : ℝ) * (1 + |τ|) ^ k) * (((k : ℝ) + 1) * (1 + |τ|)) := by gcongr
      _ = _ := by rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]; ring

lemma norm_poissonJet_imaginary_le (τ : ℝ) (k : ℕ) (x : ℝ) :
    ‖poissonJet (I * (τ : ℂ)) k x‖ ≤ Real.pi := by
  have hb := norm_integral_le_of_norm_le
    (BesselJ.integrable_weight_norm (ν := 0) (by norm_num))
    (show ∀ᵐ (u : ℝ) ∂volume.restrict (Ioo (-1 : ℝ) 1),
      ‖(I * (u : ℂ)) ^ k * BesselJ.integrand (I * (τ : ℂ)) x u‖ ≤
        (1 - u ^ 2) ^ ((0 : ℂ).re - 1 / 2) from by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have h := norm_poissonJet_integrand_le (I * (τ : ℂ)) k x hu
      rw [BesselJ.norm_weight _ hu] at h
      simpa using h)
  simpa only [poissonJet, zero_re, zero_sub, BesselJ.integral_weight_half] using hb

lemma jPrefactor_eq (ν : ℂ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    jPrefactor ν k x = falling ν k / (x : ℂ) ^ k * BesselJ.normalization ν x := by
  have hb : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [jPrefactor, Complex.cpow_sub _ _ hb, Complex.cpow_natCast, BesselJ.normalization]
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, div_pow]
  field_simp

lemma norm_jPrefactor_mul_pi (τ : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖jPrefactor (I * (τ : ℂ)) k x‖ * Real.pi =
      (‖falling (I * (τ : ℂ)) k‖ / x ^ k) * Real.sqrt (Real.cosh (Real.pi * τ)) := by
  rw [jPrefactor_eq _ _ hx, norm_mul, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hx, mul_assoc, PlusBesselTransform.norm_normalization_mul_pi τ hx]

noncomputable def jDerivativeConstant (a : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (j.factorial : ℝ) / a ^ j

/-- An explicit all-order bound, locally uniform in x and polynomial in the spectral order. -/
theorem norm_iteratedDeriv_J_imaginary_le (τ : ℝ) (k : ℕ) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    ‖iteratedDeriv k (BesselJ.J (I * (τ : ℂ))) x‖ ≤
      jDerivativeConstant a k * (1 + |τ|) ^ k * Real.sqrt (Real.cosh (Real.pi * τ)) := by
  have hx0 : 0 < x := ha.trans_le hx
  rw [iteratedDeriv_J_eq (by norm_num) k hx0]
  calc
    _ ≤ ∑ j ∈ range (k + 1), ‖(k.choose j : ℂ) * jPrefactor (I * (τ : ℂ)) j x *
        poissonJet (I * (τ : ℂ)) (k - j) x‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range (k + 1), ((k.choose j : ℝ) * (j.factorial : ℝ) / a ^ j) *
        ((1 + |τ|) ^ k * Real.sqrt (Real.cosh (Real.pi * τ))) := by
      apply sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      have hp : (1 + |τ|) ^ j ≤ (1 + |τ|) ^ k := pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg τ)) hjk
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (k.choose j : ℝ) * (‖jPrefactor (I * (τ : ℂ)) j x‖ * Real.pi) := by
          have h := norm_poissonJet_imaginary_le τ (k - j) x
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h
            (mul_nonneg (Nat.cast_nonneg (k.choose j)) (norm_nonneg (jPrefactor (I * (τ : ℂ)) j x)))
        _ = (k.choose j : ℝ) * ((‖falling (I * (τ : ℂ)) j‖ / x ^ j) * Real.sqrt (Real.cosh (Real.pi * τ))) := by
          rw [norm_jPrefactor_mul_pi τ j hx0]
        _ ≤ (k.choose j : ℝ) * (((j.factorial : ℝ) * (1 + |τ|) ^ k / a ^ j) * Real.sqrt (Real.cosh (Real.pi * τ))) := by
          gcongr
          exact norm_falling_imaginary_le τ j |>.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
        _ = _ := by ring
    _ = _ := by rw [← sum_mul]; dsimp [jDerivativeConstant]; ring

lemma continuous_poissonJet_imaginary (k : ℕ) (x : ℝ) :
    Continuous (fun τ : ℝ => poissonJet (I * (τ : ℂ)) k x) := by
  apply continuous_of_dominated (bound := fun u : ℝ => (1 - u ^ 2) ^ (-(1 / 2 : ℝ)))
  · intro τ
    exact (integrable_poissonJet_integrand (ν := I * (τ : ℂ)) (by norm_num) k x).aestronglyMeasurable
  · intro τ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h := norm_poissonJet_integrand_le (I * (τ : ℂ)) k x hu
    rw [BesselJ.norm_weight _ hu] at h
    simpa using h
  · simpa only [IntegrableOn, zero_re, zero_sub] using BesselJ.integrable_weight_norm (ν := 0) (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    apply Continuous.const_mul
    apply Continuous.const_mul
    exact (by fun_prop : Continuous (fun τ : ℝ => I * (τ : ℂ) - 1 / 2)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (BesselJ.one_sub_sq_pos hu).ne'))

lemma continuous_jPrefactor_imaginary (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Continuous (fun τ : ℝ => jPrefactor (I * (τ : ℂ)) k x) := by
  simp_rw [jPrefactor_eq _ _ hx]
  apply Continuous.mul _ (PlusBesselTransform.continuous_normalization_imaginary hx)
  apply Continuous.div_const
  unfold falling
  fun_prop

lemma continuous_iteratedDeriv_J_imaginary (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Continuous (fun τ : ℝ => iteratedDeriv k (BesselJ.J (I * (τ : ℂ))) x) := by
  have he : (fun τ : ℝ => iteratedDeriv k (BesselJ.J (I * (τ : ℂ))) x) =
      (fun τ : ℝ => ∑ j ∈ range (k + 1), (k.choose j : ℂ) *
        jPrefactor (I * (τ : ℂ)) j x * poissonJet (I * (τ : ℂ)) (k - j) x) := by
    funext τ
    exact iteratedDeriv_J_eq (by norm_num) k hx
  rw [he]
  apply continuous_finsetSum
  intro j hj
  exact (continuous_const.mul (continuous_jPrefactor_imaginary j hx)).mul
    (continuous_poissonJet_imaginary (k - j) x)

lemma contDiffOn_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (k : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv k f) (Ioi 0) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

lemma hasDerivAt_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (k : ℕ)
    {x : ℝ} (hx : 0 < x) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (((contDiffOn_iteratedDeriv hf k).differentiableOn (by simp)) x hx).differentiableAt
    (Ioi_mem_nhds hx) |>.hasDerivAt

/-- Only ordinary absolute polynomial moments are required of the spectral test. -/
def AllPolynomialMoments (h : ℝ → ℂ) : Prop :=
  ∀ k : ℕ, Integrable (fun t : ℝ => ‖h t‖ * (1 + |t|) ^ k)

noncomputable def plusKernelJet (h : ℝ → ℂ) (k : ℕ) (x t : ℝ) : ℂ :=
  iteratedDeriv k (BesselJ.J (I * ((2 * t : ℝ) : ℂ))) x /
    (Real.cosh (Real.pi * t) : ℂ) * (t : ℂ) * h t

noncomputable def plusJet (h : ℝ → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  (2 * I) * ∫ t : ℝ, plusKernelJet h k x t

lemma jDerivativeConstant_nonneg {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 ≤ jDerivativeConstant a k := by
  apply sum_nonneg
  intro j hj
  positivity

lemma norm_iteratedDeriv_J_div_cosh_le (t : ℝ) (k : ℕ) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) :
    ‖iteratedDeriv k (BesselJ.J (I * ((2 * t : ℝ) : ℂ))) x / (Real.cosh (Real.pi * t) : ℂ)‖ ≤
      (2 ^ (k + 1) * jDerivativeConstant a k) * (1 + |t|) ^ k := by
  have hc := Real.cosh_pos (Real.pi * t)
  have hC := jDerivativeConstant_nonneg ha k
  have hs : Real.sqrt (Real.cosh (Real.pi * (2 * t))) ≤ 2 * Real.cosh (Real.pi * t) := by
    have he : Real.cosh (Real.pi * (2 * t)) ≤ 2 * Real.cosh (Real.pi * t) ^ 2 := by
      rw [show Real.pi * (2 * t) = 2 * (Real.pi * t) by ring, Real.cosh_two_mul]
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * t)]
    calc
      _ ≤ Real.sqrt (2 * Real.cosh (Real.pi * t) ^ 2) := Real.sqrt_le_sqrt he
      _ = Real.sqrt 2 * Real.cosh (Real.pi * t) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hc.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2) hc.le
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ jDerivativeConstant a k * (1 + |2 * t|) ^ k * Real.sqrt (Real.cosh (Real.pi * (2 * t))) :=
      norm_iteratedDeriv_J_imaginary_le (2 * t) k ha hx
    _ ≤ jDerivativeConstant a k * (2 * (1 + |t|)) ^ k * (2 * Real.cosh (Real.pi * t)) := by
      gcongr
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    _ = _ := by rw [mul_pow, pow_succ]; ring

lemma norm_plusKernelJet_le (h : ℝ → ℂ) (k : ℕ) {a x : ℝ} (ha : 0 < a) (hx : a ≤ x) (t : ℝ) :
    ‖plusKernelJet h k x t‖ ≤
      (2 ^ (k + 1) * jDerivativeConstant a k) * (‖h t‖ * (1 + |t|) ^ (k + 1)) := by
  have hC := jDerivativeConstant_nonneg ha k
  rw [plusKernelJet, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ((2 ^ (k + 1) * jDerivativeConstant a k) * (1 + |t|) ^ k) * (1 + |t|) * ‖h t‖ := by
      gcongr
      · exact norm_iteratedDeriv_J_div_cosh_le t k ha hx
      · linarith [abs_nonneg t]
    _ = _ := by rw [pow_succ]; ring

lemma continuous_plusKernelJet (h : ℝ → ℂ) (hh : Continuous h) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Continuous (plusKernelJet h k x) :=
  ((((continuous_iteratedDeriv_J_imaginary k hx).comp (by fun_prop)).div (by fun_prop)
    (fun t => Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')).mul Complex.continuous_ofReal).mul hh

lemma integrable_plusKernelJet (h : ℝ → ℂ) (hh : Continuous h) (hm : AllPolynomialMoments h)
    (k : ℕ) {x : ℝ} (hx : 0 < x) : Integrable (plusKernelJet h k x) :=
  ((hm (k + 1)).const_mul (2 ^ (k + 1) * jDerivativeConstant x k)).mono'
    (continuous_plusKernelJet h hh k hx).aestronglyMeasurable
    (Eventually.of_forall (norm_plusKernelJet_le h k hx le_rfl))

lemma hasDerivAt_plusKernelJet (h : ℝ → ℂ) (k : ℕ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun y : ℝ => plusKernelJet h k y t) (plusKernelJet h (k + 1) x t) x := by
  exact (((hasDerivAt_iteratedDeriv (BesselSmooth.contDiffOn_J (ν := I * ((2 * t : ℝ) : ℂ))
    (by norm_num)) k hx).div_const _).mul_const _).mul_const _

/-- Every spectral derivative is differentiated under the actual integral with a polynomial moment. -/
theorem hasDerivAt_plusJet (h : ℝ → ℂ) (hh : Continuous h) (hm : AllPolynomialMoments h)
    (k : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (plusJet h k) (plusJet h (k + 1) x) x := by
  have hn : Ioi (x / 2) ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
  have hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (plusKernelJet h k y) volume := by
    filter_upwards [hn] with y hy
    exact (continuous_plusKernelJet h hh k (lt_trans (by positivity : 0 < x / 2) hy)).aestronglyMeasurable
  have hb : ∀ᵐ t : ℝ, ∀ y ∈ Ioi (x / 2), ‖plusKernelJet h (k + 1) y t‖ ≤
      (2 ^ ((k + 1) + 1) * jDerivativeConstant (x / 2) (k + 1)) *
        (‖h t‖ * (1 + |t|) ^ ((k + 1) + 1)) := by
    exact Eventually.of_forall fun t y hy => norm_plusKernelJet_le h (k + 1) (by positivity) hy.le t
  have hd : ∀ᵐ t : ℝ, ∀ y ∈ Ioi (x / 2),
      HasDerivAt (fun y : ℝ => plusKernelJet h k y t) (plusKernelJet h (k + 1) y t) y :=
    Eventually.of_forall fun t y hy => hasDerivAt_plusKernelJet h k (lt_trans (by positivity) hy) t
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hmeas
    (integrable_plusKernelJet h hh hm k hx)
    (continuous_plusKernelJet h hh (k + 1) hx).aestronglyMeasurable hb
    ((hm ((k + 1) + 1)).const_mul _) hd).2
  exact ht.const_mul (2 * I)

/-- The actual Annals plus transform is smooth for tests with all polynomial moments. -/
theorem contDiffOn_plus_transform (h : ℝ → ℂ) (hh : Continuous h) (hm : AllPolynomialMoments h) :
    ContDiffOn ℝ ∞ (PlusBesselTransform.transform h) (Ioi 0) := by
  have he : plusJet h 0 = PlusBesselTransform.transform h := by
    funext x
    simp only [plusJet, plusKernelJet, iteratedDeriv_zero, PlusBesselTransform.transform,
      PlusBesselTransform.kernel]
  rw [← he, contDiffOn_infty]
  intro n
  exact contDiffOn_sequence (plusJet h) (fun k x hx => hasDerivAt_plusJet h hh hm k hx) n 0

lemma allPolynomialMoments_of_monomials (h : ℝ → ℂ)
    (hm : ∀ k : ℕ, Integrable (fun t : ℝ => |t| ^ k * ‖h t‖)) : AllPolynomialMoments h := by
  intro k
  have h0 : Integrable (fun t : ℝ => ‖h t‖) := by simpa only [pow_zero, one_mul] using hm 0
  apply ((h0.add (hm k)).const_mul ((2 : ℝ) ^ k)).mono'
    (h0.aestronglyMeasurable.mul (by fun_prop : Continuous (fun t : ℝ => (1 + |t|) ^ k)).aestronglyMeasurable)
  apply Eventually.of_forall
  intro t
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hp : (1 + |t|) ^ k ≤ 2 ^ k * (1 + |t| ^ k) := by
    by_cases ht : |t| ≤ 1
    · calc
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ _ := by nlinarith [pow_nonneg (abs_nonneg t) k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    · calc
        _ ≤ (2 * |t|) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * |t| ^ k := mul_pow _ _ _
        _ ≤ _ := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
  have hh := mul_le_mul_of_nonneg_left hp (norm_nonneg (h t))
  nlinarith

lemma lowTest_allPolynomialMoments {T : ℝ} (hT : 1 ≤ T) :
    AllPolynomialMoments (fun t : ℝ => SpectralTest.lowTest T (t : ℂ)) :=
  allPolynomialMoments_of_monomials _ (SpectralTest.integrable_lowTest_weighted hT)

lemma shortTest_allPolynomialMoments (T : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    AllPolynomialMoments (fun t : ℝ => SpectralTest.shortTest T Δ (t : ℂ)) :=
  allPolynomialMoments_of_monomials _ (SpectralTest.integrable_shortTest_weighted hΔ T)

theorem contDiffOn_plus_lowTest {T : ℝ} (hT : 1 ≤ T) :
    ContDiffOn ℝ ∞ (PlusBesselTransform.transform (fun t : ℝ => SpectralTest.lowTest T (t : ℂ))) (Ioi 0) :=
  contDiffOn_plus_transform _ (MinusBesselTransform.continuous_lowTest_real T) (lowTest_allPolynomialMoments hT)

theorem contDiffOn_plus_shortTest (T : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ContDiffOn ℝ ∞ (PlusBesselTransform.transform (fun t : ℝ => SpectralTest.shortTest T Δ (t : ℂ))) (Ioi 0) :=
  contDiffOn_plus_transform _ (SpectralTest.continuous_shortTest_real T Δ) (shortTest_allPolynomialMoments T hΔ)

end DirichletWeylBound.BesselTransformSmooth
