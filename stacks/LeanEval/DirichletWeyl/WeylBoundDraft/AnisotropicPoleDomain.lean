module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicPoleDomain
open Complex Real Set ProductMellin AnisotropicHMellin

/-- Quantitative separation from a shifted pole on a finite transverse rectangle. -/
lemma norm_plus_ge {z : ℂ} {R y : ℝ} (hz : |z.im|≤R) :
    |y|-R≤‖z+(y:ℂ)*I-1‖ := by
  have h : |y|≤|z.im+y|+|z.im| := by
    calc
      |y|=|(z.im+y)-z.im| := by congr 1;ring
      _ ≤ |z.im+y|+|z.im| := abs_sub _ _
  have hn := Complex.abs_im_le_norm (z+(y:ℂ)*I-1)
  simp only [sub_im,add_im,mul_im,ofReal_re,I_im,ofReal_im,I_re,mul_one,mul_zero,add_zero,one_im,sub_zero] at hn
  linarith

lemma norm_minus_ge {z : ℂ} {R y : ℝ} (hz : |z.im|≤R) :
    |y|-R≤‖z-(y:ℂ)*I-1‖ := by
  simpa only [abs_neg,ofReal_neg,neg_mul,add_neg_cancel_right,sub_eq_add_neg] using
    (norm_plus_ge (y := -y) hz)

/-- All four true principal hyperplanes are separated by the same |y|-R margin. -/
lemma norm_shift_ge (s : Fin 4 → ℂ) {R y : ℝ} (hs : ∀i,|(s i).im|≤R) (i : Fin 4) :
    |y|-R≤‖CubicPhaseMellin.shift s y i-1‖ := by
  fin_cases i
  · exact norm_minus_ge (hs 0)
  · exact norm_minus_ge (hs 1)
  · exact norm_minus_ge (hs 2)
  · exact norm_plus_ge (hs 3)

lemma shift_ne_one (s : Fin 4 → ℂ) {R y : ℝ} (hs : ∀i,|(s i).im|≤R) (hy : R < |y|) (i : Fin 4) :
    CubicPhaseMellin.shift s y i≠1 := by
  intro he
  have h := norm_shift_ge s (y:=y) hs i
  rw [he,sub_self,norm_zero] at h
  linarith

/-- The reciprocal bound keeps the actual large-y gain rather than a contour-width loss. -/
lemma reciprocal_le (s : Fin 4 → ℂ) {R y : ℝ} (hs : ∀i,|(s i).im|≤R) (hy : R < |y|) (i : Fin 4) :
    ‖(CubicPhaseMellin.shift s y i-1)⁻¹‖≤1/(|y|-R) := by
  rw [norm_inv,←one_div]
  exact one_div_le_one_div_of_le (by linarith) (norm_shift_ge s hs i)

/-- The actual principal function is holomorphic at every point in the pole-free truncated domain. -/
lemma differentiableAt_principal {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (s : Fin 4 → ℂ) {R y : ℝ}
    (hs : ∀i,1/2<(s i).re) (him : ∀i,|(s i).im|≤R) (hy : R < |y|) :
    DifferentiableAt ℂ (DualAllPrimes.principal χ) (CubicPhaseMellin.shift s y) := by
  apply DualAllPrimes.differentiableAt_principal hq χ hχ _ ?_ (shift_ne_one s him hy)
  intro i
  fin_cases i <;> simpa [CubicPhaseMellin.shift] using hs _

end DirichletWeylBound.AnisotropicPoleDomain
