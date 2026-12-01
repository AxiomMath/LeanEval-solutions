module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPoleDomain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AnisotropicContourRectangle
open Complex Real MeasureTheory Set VerticalContour

/-- A finite vertical side uses dt, as in the actual inverse Mellin transform. -/
def vertical (G : ℂ → ℂ) (a R : ℝ) : ℂ := ∫t in -R..R,G ((a:ℂ)+(t:ℂ)*I)

def rectangle (a b R : ℝ) : Set ℂ := {z | z.re∈uIcc a b ∧ z.im∈uIcc (-R) R}

/-- Exact finite contour shift. There is no missing residue or silently discarded edge. -/
theorem vertical_eq_add_edges (G : ℂ → ℂ) (a b R : ℝ)
    (hG : DifferentiableOn ℂ G (rectangle a b R)) :
    vertical G b R=vertical G a R+I*(horizontalIntegral G a b (-R)-horizontalIntegral G a b R) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
    ((a:ℂ)+(-R:ℝ)*I) ((b:ℂ)+(R:ℂ)*I) (by
      apply hG.mono
      intro z hz
      change z.re∈uIcc a b ∧ z.im∈uIcc (-R) R
      simpa only [Complex.mem_reProdIm,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero,add_im,mul_im,mul_one,zero_add] using hz)
  have he : horizontalIntegral G a b (-R)-horizontalIntegral G a b R+
      I*(vertical G b R-vertical G a R)=0 := by
    simpa [horizontalIntegral,vertical,smul_eq_mul,mul_sub,sub_eq_add_neg,add_assoc,mul_add,mul_neg] using h
  linear_combination -I*he+(vertical G b R-vertical G a R)*I_sq

/-- Quantitative control retains both actual horizontal boundary values and the strip width. -/
theorem norm_difference_le (G : ℂ → ℂ) (a b R : ℝ)
    (hG : DifferentiableOn ℂ G (rectangle a b R)) (Bminus Bplus : ℝ)
    (hminus : ∀x∈uIcc a b,‖G ((x:ℂ)+(-R:ℝ)*I)‖≤Bminus)
    (hplus : ∀x∈uIcc a b,‖G ((x:ℂ)+(R:ℂ)*I)‖≤Bplus) :
    ‖vertical G b R-vertical G a R‖≤(Bminus+Bplus)*|b-a| := by
  rw [vertical_eq_add_edges G a b R hG,add_sub_cancel_left,norm_mul,norm_I,one_mul]
  have hm : ‖horizontalIntegral G a b (-R)‖≤Bminus*|b-a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hminus x (uIoc_subset_uIcc hx))
  have hp : ‖horizontalIntegral G a b R‖≤Bplus*|b-a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hplus x (uIoc_subset_uIcc hx))
  calc
    _ ≤ ‖horizontalIntegral G a b (-R)‖+‖horizontalIntegral G a b R‖ := norm_sub_le _ _
    _ ≤ Bminus*|b-a|+Bplus*|b-a| := add_le_add hm hp
    _ = _ := by ring

end DirichletWeylBound.AnisotropicContourRectangle
