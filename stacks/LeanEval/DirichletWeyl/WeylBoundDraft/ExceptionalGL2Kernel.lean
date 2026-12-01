module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GeneralGL2Kernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExceptionalAFEWeight

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace DirichletWeylBound.ExceptionalGL2AFE

/-- The genuine real-order completed product; its entire continuation is supplied separately. -/
def completed {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  (q : ℂ)^s * χ.gammaFactor (s+(ν:ℂ)) * χ.gammaFactor (s-(ν:ℂ)) * L s

/-- The central normalizer, with exact real-order central Gamma factors. -/
def normalization {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) : ℂ :=
  (q : ℂ)^(1/2 : ℂ) * χ.gammaFactor (ExceptionalAFEWeight.centralPoint ν) *
    χ.gammaFactor (ExceptionalAFEWeight.centralPoint (-ν))

/-- Ordinary at-most exponential vertical growth, with constants allowed to depend on the real strip. -/
abbrev VerticalExponentialGrowth := GeneralGL2AFE.VerticalExponentialGrowth

lemma normalization_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2) :
    normalization χ ν ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast NeZero.ne q)))
    (ExceptionalAFEWeight.central_ne_zero χ hν)) (ExceptionalAFEWeight.central_ne_zero χ (by simpa using hν))

/-- The Mellin Gaussian remains exactly exp(2j z²). -/
def kernel {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) (Λ : ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  (Λ (1/2+z)/normalization χ ν)^j * exp (((2*j : ℕ) : ℂ)*z^2)

lemma kernel_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2) (L Λ : ℂ → ℂ)
    (hcomp : ∀ s : ℂ, |ν| < s.re → Λ s = completed χ ν L s) (j : ℕ) :
    kernel χ ν Λ j 0 = L (1/2)^j := by
  have hc : completed χ ν L (1/2) = normalization χ ν * L (1/2) := by
    unfold completed normalization ExceptionalAFEWeight.centralPoint
    simp only [ofReal_neg,sub_eq_add_neg]
  simp only [kernel,add_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero,exp_zero,mul_one,hcomp (1/2) (by simpa using hν),hc]
  rw [mul_div_cancel_left₀ _ (normalization_ne_zero χ ν hν)]

lemma differentiable_kernel {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) (Λ : ℂ → ℂ)
    (hL : Differentiable ℂ Λ) (j : ℕ) : Differentiable ℂ (kernel χ ν Λ j) := by
  unfold kernel
  exact (((hL.comp (by fun_prop)).div_const _).pow j).mul (by fun_prop)

lemma kernel_even {q : ℕ} (χ : DirichletCharacter ℂ q) (ν : ℝ) (Λ : ℂ → ℂ)
    (hFE : ∀ s : ℂ, Λ (1-s) = Λ s) (j : ℕ) (z : ℂ) :
    kernel χ ν Λ j (-z) = kernel χ ν Λ j z := by
  unfold kernel
  rw [show (1/2 : ℂ)+ -z = 1-(1/2+z) by ring,hFE,neg_sq]

lemma kernel_gaussian_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2)
    (Λ : ℂ → ℂ) (hG : VerticalExponentialGrowth Λ) (j : ℕ) :
    EvenGaussianContour.GaussianStripBound (kernel χ ν Λ j) j := by
  intro c hc
  obtain ⟨C,B,hC,hB,hbound⟩ := hG (1/2-c) (1/2+c)
  let D : ℝ := ‖normalization χ ν‖
  have hD : 0 < D := norm_pos_iff.mpr (normalization_ne_zero χ ν hν)
  refine ⟨(C/D)^j*Real.exp (2*(j : ℝ)*c^2),(j : ℝ)*B,by positivity,?_⟩
  intro z hz
  have hh := hbound (1/2+z) (by simp only [add_re,div_ofNat_re,one_re]; linarith [abs_le.mp hz |>.1])
    (by simp only [add_re,div_ofNat_re,one_re]; linarith [abs_le.mp hz |>.2])
  simp only [add_im,div_ofNat_im,one_im,zero_div,zero_add] at hh
  have he : ‖exp (((2*j : ℕ) : ℂ)*z^2)‖ = Real.exp (2*(j : ℝ)*(z.re^2-z.im^2)) := by
    rw [Complex.norm_exp]
    congr 1
    simp [pow_two,mul_re]
  have hp : ‖Λ (1/2+z)/normalization χ ν‖^j ≤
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
    (ν : ℝ) (hν : |ν|<1/2) (L : ℂ → ℂ) (z : ℂ) :
    completed χ ν L (1/2+z)/normalization χ ν =
      (q : ℂ)^z * ExceptionalAFEWeight.pairRatio χ ν z * L (1/2+z) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hp := ExceptionalAFEWeight.central_ne_zero χ hν
  have hm := ExceptionalAFEWeight.central_ne_zero χ (by simpa using hν : |-ν|<1/2)
  have hqhalf : (q : ℂ)^(1/2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hq)
  have hplus : (1/2+z)+(ν : ℂ) = ExceptionalAFEWeight.centralPoint ν+z := by unfold ExceptionalAFEWeight.centralPoint; ring
  have hminus : (1/2+z)-(ν : ℂ) = ExceptionalAFEWeight.centralPoint (-ν)+z := by
    unfold ExceptionalAFEWeight.centralPoint
    simp only [ofReal_neg]
    ring
  rw [completed,normalization,Complex.cpow_add _ _ hq,hplus,hminus,ExceptionalAFEWeight.pairRatio]
  field_simp

lemma kernel_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2)
    (L Λ : ℂ → ℂ) (hcomp : ∀ s : ℂ, |ν| < s.re → Λ s = completed χ ν L s)
    (j : ℕ) (z : ℂ) (hz : |ν| < (1/2+z).re) :
    kernel χ ν Λ j z/z = L (1/2+z)^j * ExceptionalAFEWeight.integrand χ j ν (1/(q : ℝ)^j) z := by
  rw [kernel,hcomp _ hz,completed_div_normalization χ ν hν,ExceptionalAFEWeight.integrand,EisensteinAFE.conductor_power]
  simp only [mul_pow]
  ring

lemma power_eq_line_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ν : ℝ) (hν : |ν|<1/2)
    (L Λ : ℂ → ℂ) (hcomp : ∀ s : ℂ, |ν| < s.re → Λ s = completed χ ν L s)
    (hL : Differentiable ℂ Λ) (hFE : ∀ s : ℂ, Λ (1-s) = Λ s)
    (hG : VerticalExponentialGrowth Λ) (j : ℕ) (hj : 1 ≤ j)
    (c : ℝ) (hc : 0 < c) :
    L (1/2)^j = VerticalContour.verticalIntegral (fun z => kernel χ ν Λ j z/z) c / (Real.pi : ℂ) := by
  simpa only [kernel_zero χ ν hν L Λ hcomp] using EvenGaussianContour.value_zero_eq_line_integral
    (kernel χ ν Λ j) (differentiable_kernel χ ν Λ hL j) (kernel_even χ ν Λ hFE j)
    j hj (kernel_gaussian_strip χ ν hν Λ hG j) c hc

end DirichletWeylBound.ExceptionalGL2AFE
