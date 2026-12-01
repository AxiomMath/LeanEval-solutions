module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2GammaHigherDifference

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GL2GammaDerivative

open Complex Set Filter
open scoped Topology

lemma analyticAt_difference {q : ℕ} (χ : DirichletCharacter ℂ q) {z s : ℂ}
    (hz : 0 < z.re) (hzs : 0 < (z+s).re) :
    AnalyticAt ℂ (fun w : ℂ => difference χ w s) z := by
  have had (a : ℂ) (ha : 0 < a.re) : AnalyticAt ℂ digamma a := by
    have hd : DifferentiableOn ℂ digamma {w : ℂ | 0 < w.re} :=
      fun w hw => (GammaEulerMellin.hasDerivAt_digamma_series hw).differentiableAt.differentiableWithinAt
    exact hd.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds ha)
  have hp := parityShift_re_nonneg χ
  have ha : 0 < ((z+s+parityShift χ)/2).re := by rw [div_ofNat_re, add_re]; positivity
  have hb : 0 < ((z+parityShift χ)/2).re := by rw [div_ofNat_re, add_re]; positivity
  have hA : AnalyticAt ℂ (fun w : ℂ => digamma ((w+s+parityShift χ)/2)) z :=
    (had _ ha).comp (f := fun w : ℂ => (w+s+parityShift χ)/2) (x := z) (by fun_prop)
  have hB : AnalyticAt ℂ (fun w : ℂ => digamma ((w+parityShift χ)/2)) z :=
    (had _ hb).comp (f := fun w : ℂ => (w+parityShift χ)/2) (x := z) (by fun_prop)
  have h := (hA.sub hB).div_const (c := (2 : ℂ))
  apply h.congr
  have ho : IsOpen {w : ℂ | 0 < w.re ∧ 0 < (w+s).re} :=
    (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_const (continuous_re.comp (continuous_id.add_const s)))
  filter_upwards [ho.mem_nhds ⟨hz,hzs⟩] with w hw
  exact (difference_eq_digamma χ hw.1 hw.2).symm

/-- Exact restriction and chain rule for every real spectral derivative of the true log difference. -/
lemma iteratedDeriv_spectral_difference {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) (t : ℝ) {s : ℂ} (hs : -(1/2 : ℝ) < s.re) :
    iteratedDeriv n (fun u : ℝ => difference χ (AFEWeight.criticalPoint u) s) t =
      I^n * iteratedDeriv n (fun w : ℂ => difference χ w s) (AFEWeight.criticalPoint t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have he := funext ih
    rw [iteratedDeriv_succ, he]
    have ha := analyticAt_difference χ (s := s) (z := AFEWeight.criticalPoint t)
      (by simp [AFEWeight.criticalPoint]) (by simp only [AFEWeight.criticalPoint, add_re,
        div_ofNat_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; linarith)
    have hd : DifferentiableAt ℂ (iteratedDeriv n (fun w : ℂ => difference χ w s))
        (AFEWeight.criticalPoint t) := by
      rw [iteratedDeriv_eq_iterate]
      exact (ha.iterated_deriv n).differentiableAt
    have hp : HasDerivAt GL2ComplexWeight.point I (t : ℂ) := by
      have h0 := ((hasDerivAt_id (t : ℂ)).const_mul I).const_add (1/2 : ℂ)
      rw [mul_one] at h0
      exact h0
    have h := ((hd.hasDerivAt.comp (t : ℂ) hp).comp_ofReal.const_mul (I^n)).deriv
    convert h using 1
    · rfl
    · simp only [iteratedDeriv_succ, pow_succ]
      ring

/-- Every normalized real spectral log-difference derivative has the correct inverse-height power. -/
lemma norm_iteratedDeriv_spectral_difference {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) {t : ℝ} (ht : 4 ≤ |t|) {s : ℂ} (hs : -(1/4 : ℝ) ≤ s.re)
    (hsi : |s.im| ≤ |t|/4) :
    ‖iteratedDeriv n (fun u : ℝ => difference χ (AFEWeight.criticalPoint u) s) t‖ ≤
      (16*4^n*((n+1).factorial : ℝ))*2^(n+1)*‖s‖/|t|^(n+1) := by
  rw [iteratedDeriv_spectral_difference χ n t (by linarith),
    norm_mul, norm_pow, norm_I, one_pow, one_mul]
  exact norm_iteratedDeriv_difference_left_central χ n ht hs hsi

/-- The exact logarithmic factor occurring in the original GL₂ spectral derivative. -/
noncomputable def spectralLog {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (t : ℝ) : ℂ :=
  I * (difference χ (AFEWeight.criticalPoint t) s - difference χ (AFEWeight.criticalPoint (-t)) s)

lemma contDiffAt_spectral_difference {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) (t : ℝ) {s : ℂ} (hs : -(1/2 : ℝ) < s.re) :
    ContDiffAt ℝ n (fun u : ℝ => difference χ (AFEWeight.criticalPoint u) s) t := by
  have ha := analyticAt_difference χ (s := s) (z := AFEWeight.criticalPoint t)
    (by simp [AFEWeight.criticalPoint]) (by simp only [AFEWeight.criticalPoint, add_re,
      div_ofNat_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; linarith)
  have hh : ContDiffAt ℝ n (fun w : ℂ => difference χ w s) (AFEWeight.criticalPoint t) :=
    (show ContDiffAt ℂ n (fun w : ℂ => difference χ w s) (AFEWeight.criticalPoint t) from ha.contDiffAt).restrict_scalars ℝ
  apply hh.comp t
  change ContDiffAt ℝ n (fun u : ℝ => (1/2 : ℂ)+I*(u : ℂ)) t
  exact contDiffAt_const.add (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt)

/-- Every real spectral derivative of the original pair's logarithmic factor saves one extra height. -/
lemma norm_iteratedDeriv_spectralLog {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) {t : ℝ} (ht : 4 ≤ |t|) {s : ℂ} (hs : -(1/4 : ℝ) ≤ s.re)
    (hsi : |s.im| ≤ |t|/4) :
    ‖iteratedDeriv n (spectralLog χ s) t‖ ≤
      (32*4^n*((n+1).factorial : ℝ))*2^(n+1)*‖s‖/|t|^(n+1) := by
  have hd := contDiffAt_spectral_difference χ n t (by linarith : -(1/2 : ℝ)<s.re)
  have hn : ContDiffAt ℝ n (fun u : ℝ => difference χ (AFEWeight.criticalPoint (-u)) s) t :=
    (contDiffAt_spectral_difference χ n (-t) (by linarith : -(1/2 : ℝ)<s.re)).comp t (by fun_prop)
  change ‖iteratedDeriv n (fun u : ℝ => I *
    (difference χ (AFEWeight.criticalPoint u) s - difference χ (AFEWeight.criticalPoint (-u)) s)) t‖ ≤ _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sub hd hn,
    norm_mul, norm_I, one_mul]
  have hp := norm_iteratedDeriv_spectral_difference χ n ht hs hsi
  have hm := norm_iteratedDeriv_spectral_difference χ n (t := -t) (by simpa using ht) hs (by simpa using hsi)
  simp only [abs_neg] at hm
  have he := iteratedDeriv_comp_neg n (fun u : ℝ => difference χ (AFEWeight.criticalPoint u) s) t
  rw [he]
  calc
    _ ≤ ‖iteratedDeriv n (fun u : ℝ => difference χ (AFEWeight.criticalPoint u) s) t‖ +
        ‖(-1 : ℝ)^n • iteratedDeriv n (fun u : ℝ => difference χ (AFEWeight.criticalPoint u) s) (-t)‖ := norm_sub_le _ _
    _ = ‖iteratedDeriv n (fun u : ℝ => difference χ (AFEWeight.criticalPoint u) s) t‖ +
        ‖iteratedDeriv n (fun u : ℝ => difference χ (AFEWeight.criticalPoint u) s) (-t)‖ := by simp
    _ ≤ (16*4^n*((n+1).factorial : ℝ))*2^(n+1)*‖s‖/|t|^(n+1) +
        (16*4^n*((n+1).factorial : ℝ))*2^(n+1)*‖s‖/|t|^(n+1) := add_le_add hp hm
    _ = _ := by ring

/-- The all-order log-jet estimates attach to the literal original integrand through this identity. -/
lemma deriv_scaledIntegrand_eq_spectralLog {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j k : ℕ) (t y : ℝ) {s : ℂ} (hs : -(1/2 : ℝ) < s.re) :
    deriv (fun u : ℝ => GL2AFEWeightDerivative.multiplier k s *
      GL2AFEWeight.integrand χ j u y s) t =
      (j : ℂ) * (GL2AFEWeightDerivative.multiplier k s * GL2AFEWeight.integrand χ j t y s) *
        spectralLog χ s t := by
  rw [deriv_scaledIntegrand_real χ j k t y hs, spectralLog]
  ring

end DirichletWeylBound.GL2GammaDerivative
