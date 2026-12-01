module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EvenGaussianContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinAFE

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace DirichletWeylBound.GeneralGL2AFE

/-- The positive-half-plane completed product; its entire continuation is supplied separately. -/
def completed {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  (q : ℂ)^s * χ.gammaFactor (s+I*t) * χ.gammaFactor (s-I*t) * L s

/-- The central normalizer, without the central L-value. -/
def normalization {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  (q : ℂ)^(1/2 : ℂ) * χ.gammaFactor (AFEWeight.criticalPoint t) *
    χ.gammaFactor (AFEWeight.criticalPoint (-t))

/-- Ordinary at-most exponential vertical growth, with constants allowed to depend on the real strip. -/
def VerticalExponentialGrowth (F : ℂ → ℂ) : Prop :=
  ∀ a b : ℝ, ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C*Real.exp (B*|s.im|)

lemma normalization_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    normalization χ t ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast NeZero.ne q)))
    (AFEWeight.gammaFactor_critical_ne_zero χ t)) (AFEWeight.gammaFactor_critical_ne_zero χ (-t))

/-- The Mellin Gaussian remains exactly exp(2j z²). -/
def kernel {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (Λ : ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  (Λ (1/2+z)/normalization χ t)^j * exp (((2*j : ℕ) : ℂ)*z^2)

lemma kernel_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (L Λ : ℂ → ℂ)
    (hcomp : ∀ s : ℂ, 0 < s.re → Λ s = completed χ t L s) (j : ℕ) :
    kernel χ t Λ j 0 = L (1/2)^j := by
  have hc : completed χ t L (1/2) = normalization χ t * L (1/2) := by
    unfold completed normalization AFEWeight.criticalPoint
    simp only [ofReal_neg,mul_neg,sub_eq_add_neg]
  simp only [kernel,add_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero,exp_zero,mul_one,hcomp (1/2) (by norm_num),hc]
  rw [mul_div_cancel_left₀ _ (normalization_ne_zero χ t)]

lemma differentiable_kernel {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (Λ : ℂ → ℂ)
    (hL : Differentiable ℂ Λ) (j : ℕ) : Differentiable ℂ (kernel χ t Λ j) := by
  unfold kernel
  exact (((hL.comp (by fun_prop)).div_const _).pow j).mul (by fun_prop)

lemma kernel_even {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (Λ : ℂ → ℂ)
    (hFE : ∀ s : ℂ, Λ (1-s) = Λ s) (j : ℕ) (z : ℂ) :
    kernel χ t Λ j (-z) = kernel χ t Λ j z := by
  unfold kernel
  rw [show (1/2 : ℂ)+ -z = 1-(1/2+z) by ring,hFE,neg_sq]

lemma kernel_gaussian_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (Λ : ℂ → ℂ) (hG : VerticalExponentialGrowth Λ) (j : ℕ) :
    EvenGaussianContour.GaussianStripBound (kernel χ t Λ j) j := by
  intro c hc
  obtain ⟨C,B,hC,hB,hbound⟩ := hG (1/2-c) (1/2+c)
  let D : ℝ := ‖normalization χ t‖
  have hD : 0 < D := norm_pos_iff.mpr (normalization_ne_zero χ t)
  refine ⟨(C/D)^j*Real.exp (2*(j : ℝ)*c^2),(j : ℝ)*B,by positivity,?_⟩
  intro z hz
  have hh := hbound (1/2+z) (by simp only [add_re,div_ofNat_re,one_re]; linarith [abs_le.mp hz |>.1])
    (by simp only [add_re,div_ofNat_re,one_re]; linarith [abs_le.mp hz |>.2])
  simp only [add_im,div_ofNat_im,one_im,zero_div,zero_add] at hh
  have he : ‖exp (((2*j : ℕ) : ℂ)*z^2)‖ = Real.exp (2*(j : ℝ)*(z.re^2-z.im^2)) := by
    rw [Complex.norm_exp]
    congr 1
    simp [pow_two,mul_re]
  have hp : ‖Λ (1/2+z)/normalization χ t‖^j ≤
      (C/D)^j*Real.exp (((j : ℝ)*B)*|z.im|) := by
    rw [norm_div]
    calc
      _ ≤ (C*Real.exp (B*|z.im|)/D)^j := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hh hD.le) j
      _ = _ := by rw [mul_div_right_comm,mul_pow,← Real.exp_nat_mul]; congr 2; ring
  rw [kernel,norm_mul,norm_pow,he]
  calc
    _ ≤ ((C/D)^j*Real.exp (((j : ℝ)*B)*|z.im|))*Real.exp (2*(j : ℝ)*(z.re^2-z.im^2)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ ≤ ((C/D)^j*Real.exp (((j : ℝ)*B)*|z.im|))*Real.exp (2*(j : ℝ)*(c^2-z.im^2)) := by
      have : z.re^2 ≤ c^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg z.re) hc).mpr hz
      gcongr
    _ = _ := by
      unfold GaussianMellinComplement.envelope
      simp only [pow_zero,one_mul]
      rw [show 2*(j : ℝ)*(c^2-z.im^2) = 2*(j : ℝ)*c^2-2*(j : ℝ)*z.im^2 by ring,Real.exp_sub,Real.exp_sub]
      ring

lemma completed_div_normalization {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (L : ℂ → ℂ) (z : ℂ) :
    completed χ t L (1/2+z)/normalization χ t =
      (q : ℂ)^z * GL2AFEWeight.pairRatio χ t z * L (1/2+z) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hp := AFEWeight.gammaFactor_critical_ne_zero χ t
  have hm := AFEWeight.gammaFactor_critical_ne_zero χ (-t)
  have hqhalf : (q : ℂ)^(1/2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq)
  have hplus : (1/2+z)+I*(t : ℂ) = AFEWeight.criticalPoint t+z := by unfold AFEWeight.criticalPoint; ring
  have hminus : (1/2+z)-I*(t : ℂ) = AFEWeight.criticalPoint (-t)+z := by
    unfold AFEWeight.criticalPoint
    simp only [ofReal_neg]
    ring
  rw [completed,normalization,Complex.cpow_add _ _ hq,hplus,hminus,GL2AFEWeight.pairRatio]
  field_simp

lemma kernel_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (L Λ : ℂ → ℂ) (hcomp : ∀ s : ℂ, 0 < s.re → Λ s = completed χ t L s)
    (j : ℕ) (z : ℂ) (hz : 0 < (1/2+z).re) :
    kernel χ t Λ j z/z = L (1/2+z)^j * GL2AFEWeight.integrand χ j t (1/(q : ℝ)^j) z := by
  rw [kernel,hcomp _ hz,completed_div_normalization,GL2AFEWeight.integrand,EisensteinAFE.conductor_power]
  simp only [mul_pow]
  ring

lemma power_eq_line_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (L Λ : ℂ → ℂ) (hcomp : ∀ s : ℂ, 0 < s.re → Λ s = completed χ t L s)
    (hL : Differentiable ℂ Λ) (hFE : ∀ s : ℂ, Λ (1-s) = Λ s)
    (hG : VerticalExponentialGrowth Λ) (j : ℕ) (hj : 1 ≤ j)
    (c : ℝ) (hc : 0 < c) :
    L (1/2)^j = VerticalContour.verticalIntegral (fun z => kernel χ t Λ j z/z) c / (Real.pi : ℂ) := by
  simpa only [kernel_zero χ t L Λ hcomp] using EvenGaussianContour.value_zero_eq_line_integral
    (kernel χ t Λ j) (differentiable_kernel χ t Λ hL j) (kernel_even χ t Λ hFE j)
    j hj (kernel_gaussian_strip χ t Λ hG j) c hc

end DirichletWeylBound.GeneralGL2AFE
