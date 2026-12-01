module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin
public import Mathlib.MeasureTheory.Group.Integral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MellinScaling
open Complex Real MeasureTheory Set ProductMellin
open scoped Topology ContDiff

variable {d : ℕ}

def scalePoint (L : Fin d → ℝ) (x : Space d) : Space d :=
  WithLp.toLp 2 (fun i => x i/L i)

def dilate (L : Fin d → ℝ) (f : Space d → ℂ) (x : Space d) : ℂ := f (scalePoint L x)

def logScale (L : Fin d → ℝ) : Space d := WithLp.toLp 2 (fun i => Real.log (L i))

def factor (L : Fin d → ℝ) (s : Fin d → ℂ) : ℂ :=
  Complex.exp (∑ i, s i*(Real.log (L i) : ℂ))

/-- Positive coordinate dilation becomes exact translation in logarithmic coordinates. -/
theorem scalePoint_expPoint (L : Fin d → ℝ) (hL : ∀ i, 0 < L i) (u : Space d) :
    scalePoint L (expPoint u) = expPoint (u+logScale L) := by
  apply PiLp.ext
  intro i
  change Real.exp (-u i)/L i = Real.exp (-(u i+Real.log (L i)))
  simp only [neg_add,Real.exp_add,Real.exp_neg,Real.exp_log (hL i),div_eq_mul_inv]

/-- The actual d-dimensional Mellin integral has the exact positive-dilation factor. -/
theorem mellin_dilate (L : Fin d → ℝ) (hL : ∀ i, 0 < L i)
    (f : Space d → ℂ) (s : Fin d → ℂ) :
    mellin (dilate L f) s = factor L s*mellin f s := by
  rw [mellin_eq_logIntegral,mellin_eq_logIntegral]
  rw [← integral_add_right_eq_self
    (fun u : Space d => Complex.exp (-∑ i, s i*(u i : ℂ))*f (expPoint u)) (logScale L)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [dilate,scalePoint_expPoint L hL]
  rw [← mul_assoc,factor,← Complex.exp_add]
  congr 2
  simp only [PiLp.add_apply,logScale,Complex.ofReal_add,mul_add,Finset.sum_add_distrib]
  ring

/-- Absolute dilation factor on a vertical product line; no imaginary-coordinate loss. -/
theorem norm_factor (L : Fin d → ℝ) (hL : ∀ i, 0 < L i)
    (σ : Fin d → ℝ) (t : Space d) :
    ‖factor L (verticalLine σ t)‖ = ∏ i, (L i)^(σ i) := by
  rw [factor,Complex.norm_exp]
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,verticalLine,Complex.add_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,zero_mul,sub_self,add_zero]
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (hL i)]
  congr 1
  ring

/-- The literal vertical Mellin spectrum retains the exact anisotropic scale factor. -/
theorem norm_vertical_dilate (L : Fin d → ℝ) (hL : ∀ i, 0 < L i)
    (f : Space d → ℂ) (σ : Fin d → ℝ) (t : Space d) :
    ‖verticalSpectrum (dilate L f) σ t‖ =
      (∏ i, (L i)^(σ i))*‖verticalSpectrum f σ t‖ := by
  rw [verticalSpectrum,mellin_dilate L hL,norm_mul,norm_factor L hL]
  rfl

/-- Dilation preserves genuine smoothness. -/
theorem contDiff_dilate (L : Fin d → ℝ) {f : Space d → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dilate L f) := by
  exact hf.comp (PiLp.contDiff_toLp.comp (contDiff_pi.mpr (fun i =>
    (contDiff_coordinate i).div_const (L i))))

/-- Positive support boxes scale coordinate by coordinate. -/
theorem support_dilate (L : Fin d → ℝ) (hL : ∀ i, 0 < L i)
    {f : Space d → ℂ} {a b : Fin d → ℝ} (hs : Function.support f ⊆ box a b) :
    Function.support (dilate L f) ⊆ box (fun i => L i*a i) (fun i => L i*b i) := by
  intro x hx i
  have hi := hs hx i
  change a i ≤ x i/L i ∧ x i/L i ≤ b i at hi
  exact ⟨by simpa only [mul_comm] using (le_div_iff₀ (hL i)).mp hi.1,
    by simpa only [mul_comm] using (div_le_iff₀ (hL i)).mp hi.2⟩

/-- Every genuine rapid-decay seminorm scales by the exact same positive factor. -/
theorem weighted_spectrum_bound (L : Fin d → ℝ) (hL : ∀ i, 0 < L i)
    {f : Space d → ℂ} (σ : Fin d → ℝ) (N : ℕ) {B : ℝ}
    (hb : ∀ t : Space d, (1+‖t‖)^N*‖verticalSpectrum f σ t‖ ≤ B) (t : Space d) :
    (1+‖t‖)^N*‖verticalSpectrum (dilate L f) σ t‖ ≤ (∏ i, (L i)^(σ i))*B := by
  rw [norm_vertical_dilate L hL]
  calc
    _ = (∏ i, (L i)^(σ i))*((1+‖t‖)^N*‖verticalSpectrum f σ t‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb t) (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hL i).le _))

end DirichletWeylBound.MellinScaling
