module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortTestBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortTest
open Complex Set MeasureTheory

/-- A new admissible test; the frozen original paired reciprocal-cosh test is unchanged. -/
def test (T Δ : ℝ) (z : ℂ) : ℂ :=
  ((z^2+1/4)/((T:ℂ)^2+1/4))*SpectralTest.shortTest T Δ z

lemma original_half_nonzero {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) :
    SpectralTest.shortTest T Δ (I*(1/2:ℂ))≠0 := by
  have h := SpectralTest.shortTest_exceptional_pos hΔ T (y:=1/2) (by norm_num)
  norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at h
  intro hz
  rw [hz,zero_re] at h
  linarith

lemma even (T Δ : ℝ) (z : ℂ) : test T Δ (-z)=test T Δ z := by
  simp only [test,neg_sq,SpectralTest.shortTest_even]

lemma half_zero (T Δ : ℝ) : test T Δ (I*(1/2:ℂ))=0 := by
  have h : (I*(1/2:ℂ))^2+1/4=0 := by norm_num [mul_pow]
  simp only [test,h,zero_div,zero_mul]

lemma neg_half_zero (T Δ : ℝ) : test T Δ (-(I*(1/2:ℂ)))=0 := by rw [even,half_zero]

lemma real_eq (T Δ t : ℝ) : test T Δ (t:ℂ)=
    Complex.ofReal ((t^2+1/4)/(T^2+1/4))*SpectralTest.shortTest T Δ (t:ℂ) := by
  simp only [test,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat]

lemma real_pos (T Δ t : ℝ) : 0<(test T Δ (t:ℂ)).re := by
  rw [real_eq,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_pos (by positivity) (SpectralTest.shortTest_real_pos T Δ t)

lemma lower {T Δ t : ℝ} (hΔ : 1≤Δ) (hT : 0≤T) (ht : t∈Icc T (T+1)) :
    1/Real.cosh 1≤(test T Δ (t:ℂ)).re := by
  have hr : 1≤(t^2+1/4)/(T^2+1/4) := (le_div_iff₀ (by positivity)).mpr (by nlinarith [ht.1])
  rw [real_eq,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact (SpectralTest.shortTest_lower hΔ ht).trans
    (le_mul_of_one_le_left (SpectralTest.shortTest_real_pos T Δ t).le hr)

lemma imaginary_eq (T Δ ν : ℝ) : test T Δ (I*(ν:ℂ))=
    Complex.ofReal ((1/4-ν^2)/(T^2+1/4))*SpectralTest.shortTest T Δ (I*(ν:ℂ)) := by
  unfold test
  congr 1
  push_cast
  rw [mul_pow,I_sq]
  ring

lemma exceptional_pos {Δ ν : ℝ} (hΔ : 1≤Δ) (T : ℝ) (hν : |ν|<1/2) :
    0<(test T Δ (I*(ν:ℂ))).re := by
  rw [imaginary_eq,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  have hn : 0<(1/4:ℝ)-ν^2 := by have h:=abs_lt.mp hν;nlinarith [sq_abs ν]
  exact mul_pos (div_pos hn (by positivity)) (SpectralTest.shortTest_exceptional_pos hΔ T hν.le)

lemma holomorphic {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) :
    DifferentiableOn ℂ (test T Δ) {z : ℂ | |z.im|<1} := by
  exact (((differentiable_id.pow 2).add_const (1/4)).div_const ((T:ℂ)^2+1/4)).differentiableOn.mul
    (SpectralTest.holomorphic_shortTest hΔ T)

lemma continuous_real (T Δ : ℝ) : Continuous (fun t : ℝ => test T Δ (t:ℂ)) := by
  simp_rw [test]
  exact ((by fun_prop : Continuous (fun t : ℝ => ((t:ℂ)^2+1/4)/((T:ℂ)^2+1/4))).mul
    (SpectralTest.continuous_shortTest_real T Δ))

lemma norm_factor {z : ℂ} (hz : |z.im|≤1) (T : ℝ) :
    ‖(z^2+1/4)/((T:ℂ)^2+1/4)‖≤2*(1+|z.re|)^2/(T^2+1/4) := by
  have hd : ‖(T:ℂ)^2+1/4‖=T^2+1/4 := by
    have he : (T:ℂ)^2+1/4=Complex.ofReal (T^2+1/4) := by push_cast;rfl
    rw [he]
    exact Complex.norm_of_nonneg (by positivity)
  rw [norm_div,hd]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := norm_add_le (z^2) (1/4:ℂ)
  rw [norm_pow,Complex.sq_norm,Complex.normSq_apply] at h
  norm_num at h
  have hz' := abs_le.mp hz
  nlinarith [sq_abs z.re,abs_nonneg z.re]

lemma norm_strip {Δ : ℝ} (hΔ : 1≤Δ) (T : ℝ) {z : ℂ} (hz : |z.im|≤1) :
    ‖test T Δ z‖≤(4/Real.cos 1)/(T^2+1/4)*(1+|z.re|)^2*
      (Real.exp (-|(z.re-T)/Δ|)+Real.exp (-|(z.re+T)/Δ|)) := by
  rw [test,norm_mul]
  exact (mul_le_mul (norm_factor hz T) (ShortTestBounds.norm_shortTest_strip hΔ T hz)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma norm_real_le (T Δ t : ℝ) :
    ‖test T Δ (t:ℂ)‖≤(2/(T^2+1/4))*(1+|t|)^2*‖SpectralTest.shortTest T Δ (t:ℂ)‖ := by
  rw [test,norm_mul]
  exact (mul_le_mul_of_nonneg_right (norm_factor (by simp) T) (norm_nonneg _)).trans_eq (by simp only [Complex.ofReal_re];ring)

/-- Full centered reciprocal-cosh tails survive the admissibility polynomial. -/
theorem exists_weighted_moment (n : ℕ) : ∃C : ℝ,0<C ∧ ∀T Δ : ℝ,1≤Δ → Δ≤T →
    Integrable (fun t : ℝ => (1+|t|)^n*‖test T Δ (t:ℂ)‖) ∧
      (∫t : ℝ,(1+|t|)^n*‖test T Δ (t:ℂ)‖)≤C*Δ*T^n := by
  obtain ⟨C,hC,hb⟩ := ShortTestBounds.exists_weighted_moment (n+2)
  refine ⟨2*C,by positivity,?_⟩
  intro T Δ hΔ hDT
  have hT : 1≤T := hΔ.trans hDT
  have ht : 0<T := zero_lt_one.trans_le hT
  obtain ⟨hs,hh⟩ := hb T Δ hΔ hDT
  have hp (t : ℝ) : (1+|t|)^n*‖test T Δ (t:ℂ)‖≤
      (2/(T^2+1/4))*((1+|t|)^(n+2)*‖SpectralTest.shortTest T Δ (t:ℂ)‖) := by
    apply (mul_le_mul_of_nonneg_left (norm_real_le T Δ t) (by positivity)).trans_eq
    rw [pow_add]
    ring
  have hi : Integrable (fun t : ℝ => (1+|t|)^n*‖test T Δ (t:ℂ)‖) := (hs.const_mul (2/(T^2+1/4))).mono'
    (((by fun_prop : Continuous (fun t : ℝ => (1+|t|)^n)).mul (continuous_real T Δ).norm).aestronglyMeasurable)
    (by filter_upwards [] with t;rw [Real.norm_of_nonneg (by positivity)];exact hp t)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫t : ℝ,(2/(T^2+1/4))*((1+|t|)^(n+2)*‖SpectralTest.shortTest T Δ (t:ℂ)‖) :=
      integral_mono hi (hs.const_mul _) hp
    _ = (2/(T^2+1/4))*(∫t : ℝ,(1+|t|)^(n+2)*‖SpectralTest.shortTest T Δ (t:ℂ)‖) := integral_const_mul _ _
    _ ≤ (2/(T^2+1/4))*(C*Δ*T^(n+2)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (2*C)*Δ*T^n := by
      rw [pow_add]
      have h : T^2/(T^2+1/4)≤1 := (div_le_one (by positivity)).mpr (by linarith)
      calc
        _ = ((2*C)*Δ*T^n)*(T^2/(T^2+1/4)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) h

end DirichletWeylBound.AdmissibleShortTest
