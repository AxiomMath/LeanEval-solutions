module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaTruncation
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripFourth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ZetaStripKernel
open Complex Real MeasureTheory Set

/-- A pole-removed zeta factor whose boundary norms retain fourth-moment strength. -/
def boundedZeta (s : ℂ) : ℂ := riemannZeta₁ s/(s+1)

lemma denominator_norm (s : ℂ) (hs : 0 ≤ s.re) : 1 ≤ ‖s+1‖ := by
  have h := Complex.abs_re_le_norm (s+1)
  simp only [Complex.add_re,Complex.one_re,abs_of_nonneg (by linarith : 0 ≤ s.re+1)] at h
  linarith

lemma denominator_ne_zero (s : ℂ) (hs : 0 ≤ s.re) : s+1 ≠ 0 := by
  have h := denominator_norm s hs
  exact norm_pos_iff.mp (by linarith)

lemma boundedZeta_eq {s : ℂ} (hs : s ≠ 1) : boundedZeta s = (s-1)*riemannZeta s/(s+1) := by
  rw [boundedZeta,riemannZeta_eq_inv_sub_mul hs]
  field_simp

/-- On the closed right half-plane, regularization costs only an absolute boundary factor. -/
lemma norm_boundedZeta_le {s : ℂ} (hs : 0 ≤ s.re) (hs1 : s ≠ 1) :
    ‖boundedZeta s‖ ≤ 3*‖riemannZeta s‖ := by
  have hd := denominator_norm s hs
  have hd0 : 0 < ‖s+1‖ := by linarith
  have hn : ‖s-1‖ ≤ ‖s+1‖+2 := by
    calc
      _ = ‖(s+1)-(2:ℂ)‖ := by congr 1; ring
      _ ≤ _ := by simpa using norm_sub_le (s+1) (2:ℂ)
  rw [boundedZeta_eq hs1,norm_div,norm_mul]
  apply (div_le_iff₀ hd0).mpr
  nlinarith [norm_nonneg (riemannZeta s)]

/-- Recovery of the actual zeta value keeps the distance c to its pole explicit. -/
lemma norm_zeta_le_bounded (c t : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ‖riemannZeta ((1-c : ℝ)+I*(t : ℂ))‖ ≤ (1+2/c)*‖boundedZeta ((1-c : ℝ)+I*(t : ℂ))‖ := by
  let s : ℂ := (1-c : ℝ)+I*(t : ℂ)
  have hsre : s.re = 1-c := by simp [s]
  have hs : 0 ≤ s.re := by rw [hsre]; linarith
  have hd : c ≤ ‖s-1‖ := by
    have h := Complex.abs_re_le_norm (s-1)
    simpa [hsre,abs_of_pos hc] using h
  have hd0 : 0 < ‖s-1‖ := hc.trans_le hd
  have hs1 : s ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hd0)
  have hz : riemannZeta s = boundedZeta s*(s+1)/(s-1) := by
    rw [boundedZeta_eq hs1]
    field_simp [denominator_ne_zero s hs]
  have hn : ‖s+1‖ ≤ ‖s-1‖+2 := by
    calc
      _ = ‖(s-1)+(2:ℂ)‖ := by congr 1; ring
      _ ≤ _ := by simpa using norm_add_le (s-1) (2:ℂ)
  have hr : ‖s+1‖/‖s-1‖ ≤ 1+2/c := by
    calc
      _ ≤ (‖s-1‖+2)/‖s-1‖ := div_le_div_of_nonneg_right hn hd0.le
      _ = 1+2/‖s-1‖ := by field_simp
      _ ≤ _ := by gcongr
  change ‖riemannZeta s‖ ≤ _
  rw [hz,norm_div,norm_mul,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- The true regularized zeta function has quadratic growth on the wider positive strip. -/
lemma norm_regularized_le {s : ℂ} (hs : (1/4:ℝ) ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ 5*(1+‖s‖)^2 := by
  have hspos : 0 < s.re := by linarith
  have hr : ‖ZetaTruncation.remainder 1 s‖ ≤ 4 := by
    have hb := ZetaTruncation.norm_remainder_le (N := 1) (by norm_num) hspos
    norm_num only [Real.one_rpow] at hb
    exact hb.trans ((div_le_iff₀ hspos).mpr (by linarith))
  have he : riemannZeta₁ s = (s-1)*(1-s*ZetaTruncation.remainder 1 s)+1 := by
    rw [ZetaTruncation.regularized_zeta_eq (N := 1) (by norm_num) hspos]
    simp [ZetaTruncation.regularizedApprox,ZetaTruncation.partialSum]
  rw [he]
  calc
    _ ≤ ‖s-1‖*‖1-s*ZetaTruncation.remainder 1 s‖+1 := by
      simpa only [norm_mul,norm_one] using norm_add_le ((s-1)*(1-s*ZetaTruncation.remainder 1 s)) 1
    _ ≤ (‖s‖+1)*(1+‖s‖*4)+1 := by
      apply add_le_add _ le_rfl
      apply mul_le_mul
      · simpa only [norm_one] using norm_sub_le s 1
      · calc
          _ ≤ 1+‖s‖*‖ZetaTruncation.remainder 1 s‖ := by
            simpa only [norm_one,norm_mul] using norm_sub_le (1 : ℂ) (s*ZetaTruncation.remainder 1 s)
          _ ≤ _ := by gcongr
      · exact norm_nonneg _
      · positivity
    _ ≤ _ := by nlinarith [norm_nonneg s]

lemma norm_boundedZeta_strip (z : ℂ) (hz : -(1/4:ℝ) ≤ z.re ∧ z.re ≤ 5/4) :
    ‖boundedZeta (1/2+z)‖ ≤ 45*Real.exp (2*|z.im|) := by
  have hs : (1/4:ℝ) ≤ (1/2+z).re := by simp only [add_re,div_ofNat_re,one_re]; linarith [hz.1]
  have hn : ‖(1/2:ℂ)+z‖ ≤ 2+|z.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im ((1/2:ℂ)+z)
    simp only [add_re,add_im,div_ofNat_re,div_ofNat_im,one_re,one_im,zero_div,zero_add] at h
    rw [abs_of_nonneg (by linarith [hz.1] : 0 ≤ 1/2+z.re)] at h
    linarith [hz.2]
  have hexp : 1+|z.im| ≤ Real.exp |z.im| := by simpa [add_comm] using Real.add_one_le_exp |z.im|
  have hb : ‖boundedZeta (1/2+z)‖ ≤ 5*(1+‖(1/2:ℂ)+z‖)^2 := by
    rw [boundedZeta,norm_div]
    exact (div_le_self (norm_nonneg _) (denominator_norm _ (by linarith))).trans (norm_regularized_le hs)
  calc
    _ ≤ 5*(3*(1+|z.im|))^2 := hb.trans (by gcongr; linarith [abs_nonneg z.im])
    _ ≤ 5*(3*Real.exp |z.im|)^2 := by gcongr
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; norm_num; ring

lemma continuous_boundedZeta_line (σ : ℝ) (hσ : 0 ≤ σ) :
    Continuous (fun y : ℝ => boundedZeta ((σ : ℂ)+I*y)) := by
  have hz := differentiable_riemannZeta₁.continuous
  unfold boundedZeta
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro y
  exact denominator_ne_zero _ (by simpa using hσ)

/-- The Gaussian interpolation kernel is holomorphic on the true open wide strip. -/
def kernel (T : ℝ) (z : ℂ) : ℂ := boundedZeta (1/2+z)^2*Complex.exp (((T^2)⁻¹ : ℝ)*z^2)

lemma differentiableOn_kernel (T : ℝ) :
    DifferentiableOn ℂ (kernel T) {z | -(1/2:ℝ) < z.re ∧ z.re < 3/2} := by
  intro z hz
  have hs : 0 ≤ ((1/2:ℂ)+z).re := by simp only [add_re,div_ofNat_re,one_re]; linarith [hz.1]
  have hf : DifferentiableAt ℂ (fun z : ℂ => boundedZeta (1/2+z)) z := by
    unfold boundedZeta
    exact ((differentiable_riemannZeta₁ _).comp z ((differentiableAt_const (1/2:ℂ)).add differentiableAt_id)).div
      (by fun_prop) (denominator_ne_zero _ hs)
  exact ((hf.pow 2).mul (by fun_prop)).differentiableWithinAt

lemma kernel_decay {T : ℝ} (hT : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ b : ℝ, 0 < b ∧ ∀ z : ℂ,
      -(1/4:ℝ) ≤ z.re ∧ z.re ≤ 5/4 → ‖kernel T z‖ ≤ K*Real.exp (-b*z.im^2) := by
  obtain ⟨K,hK,hk⟩ := StripFourth.scaled_gaussian_decay
    (f := fun z => boundedZeta (1/2+z)^2) (A := 45^2) (B := 4) (b := (T^2)⁻¹)
    (by positivity) (by positivity) (by
      intro z hz
      rw [norm_pow]
      calc
        _ ≤ (45*Real.exp (2*|z.im|))^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_boundedZeta_strip z hz) 2
        _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; congr 1; congr 1; ring)
  exact ⟨K,hK,(T^2)⁻¹/2,by positivity,hk⟩

lemma norm_kernel_sq (T x y : ℝ) : ‖kernel T ((x : ℂ)+I*y)‖^2 =
    ‖boundedZeta (1/2+(x : ℂ)+I*y)‖^4*Real.exp (2*(T^2)⁻¹*(x^2-y^2)) := by
  unfold kernel
  rw [norm_mul,mul_pow,norm_pow,← pow_mul,Complex.norm_exp,← Real.exp_nat_mul]
  congr 1
  · simp only [add_assoc]
  · congr 1; simp [pow_two]; ring

lemma kernel_mass_le {T : ℝ} (hT : 0 < T) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Integrable (fun y : ℝ => ‖kernel T ((x : ℂ)+I*y)‖^2) ∧
    (∫ y : ℝ, ‖kernel T ((x : ℂ)+I*y)‖^2) ≤
      (∫ y : ℝ, ‖kernel T (I*y)‖^2)+∫ y : ℝ, ‖kernel T (1+I*y)‖^2 :=
  (StripL2.gaussian_strip_l2 (kernel T) (differentiableOn_kernel T) (kernel_decay hT)).2.2 x hx0 hx1

end DirichletWeylBound.ZetaStripKernel
