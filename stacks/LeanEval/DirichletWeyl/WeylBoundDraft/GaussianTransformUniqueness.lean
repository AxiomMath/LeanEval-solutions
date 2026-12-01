module

import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianPositiveCoordinate
import LeanEval.DirichletWeyl.WeylBoundDraft.SignedMomentUniqueness
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.GaussianTransformUniqueness
open Complex Real MeasureTheory Set GaussianPositiveCoordinate

/-- Uniqueness from actual dx-Gaussian integrals, with only the stated integrability and continuity. -/
lemma real_zero (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0))
    (hi : ∀ p : ℝ, 0 < p → IntegrableOn (fun x => Real.exp (-p * x ^ 2) * f x) (Ioi 0))
    (hz : ∀ p : ℝ, 0 < p → (∫ x in Ioi (0 : ℝ), Real.exp (-p * x ^ 2) * f x) = 0) :
    ∀ x : ℝ, 0 < x → f x = 0 := by
  let μ : Measure Positive := (volume : Measure ℝ).comap Subtype.val
  let w : Positive → ℝ := fun x => Real.exp (-(x.val ^ 2)) * f x.val
  have hw : Integrable w μ := by
    have h := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mp (hi 1 zero_lt_one)
    change Integrable (fun x : Positive => Real.exp (-1 * x.val ^ 2) * f x.val) μ at h
    simpa only [neg_one_mul] using h
  have hm : ∀ n : ℕ, (∫ x : Positive, coordinate x ^ n * w x ∂μ) = 0 := by
    intro n
    change (∫ x : Positive, Real.exp (-(x.val ^ 2)) ^ n *
      (Real.exp (-(x.val ^ 2)) * f x.val) ∂μ) = 0
    simp_rw [← mul_assoc, power_weight]
    change (∫ x : Positive, Real.exp (-((n : ℝ) + 1) * x.val ^ 2) * f x.val
      ∂(volume : Measure ℝ).comap Subtype.val) = 0
    exact (integral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioi
      (fun x : ℝ => Real.exp (-((n : ℝ) + 1) * x ^ 2) * f x)).trans
        (hz ((n : ℝ) + 1) (by positivity))
  have ha := SignedMomentUniqueness.ae_zero coordinate coordinate_injective μ w hw hm
  have hc : Continuous w := by
    exact continuous_coordinate.mul hf.domRestrict
  have he : w = 0 := Measure.eq_of_ae_eq ha hc continuous_const
  intro x hx
  have h := congrFun he ⟨x, hx⟩
  change Real.exp (-(x ^ 2)) * f x = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (Real.exp_ne_zero _)

lemma complex_zero (f : ℝ → ℂ) (hf : ContinuousOn f (Ioi 0))
    (hi : ∀ p : ℝ, 0 < p → IntegrableOn (fun x => (Real.exp (-p * x ^ 2) : ℂ) * f x) (Ioi 0))
    (hz : ∀ p : ℝ, 0 < p → (∫ x in Ioi (0 : ℝ), (Real.exp (-p * x ^ 2) : ℂ) * f x) = 0) :
    ∀ x : ℝ, 0 < x → f x = 0 := by
  have hr : ∀ x : ℝ, 0 < x → (f x).re = 0 := by
    apply real_zero (fun x => (f x).re) (Complex.continuous_re.comp_continuousOn hf)
    · intro p hp
      have h := (hi p hp).re
      change IntegrableOn (fun x => ((Real.exp (-p * x ^ 2) : ℂ) * f x).re) (Ioi 0) at h
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h
    · intro p hp
      have h := integral_re (hi p hp)
      change (∫ x in Ioi (0 : ℝ), ((Real.exp (-p * x ^ 2) : ℂ) * f x).re) =
        (∫ x in Ioi (0 : ℝ), (Real.exp (-p * x ^ 2) : ℂ) * f x).re at h
      rw [hz p hp] at h
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] using h
  have him : ∀ x : ℝ, 0 < x → (f x).im = 0 := by
    apply real_zero (fun x => (f x).im) (Complex.continuous_im.comp_continuousOn hf)
    · intro p hp
      have h := (hi p hp).im
      change IntegrableOn (fun x => ((Real.exp (-p * x ^ 2) : ℂ) * f x).im) (Ioi 0) at h
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using h
    · intro p hp
      have h := integral_im (hi p hp)
      change (∫ x in Ioi (0 : ℝ), ((Real.exp (-p * x ^ 2) : ℂ) * f x).im) =
        (∫ x in Ioi (0 : ℝ), (Real.exp (-p * x ^ 2) : ℂ) * f x).im at h
      rw [hz p hp] at h
      simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] using h
  intro x hx
  exact Complex.ext (hr x hx) (him x hx)

/-- Pointwise equality of continuous functions from their Gaussian transforms on the positive axis. -/
theorem eq (F G : ℝ → ℂ) (hF : ContinuousOn F (Ioi 0)) (hG : ContinuousOn G (Ioi 0))
    (hi : ∀ p : ℝ, 0 < p → IntegrableOn (fun x => (Real.exp (-p * x ^ 2) : ℂ) * (F x - G x)) (Ioi 0))
    (hz : ∀ p : ℝ, 0 < p → (∫ x in Ioi (0 : ℝ), (Real.exp (-p * x ^ 2) : ℂ) * (F x - G x)) = 0) :
    ∀ x : ℝ, 0 < x → F x = G x := by
  intro x hx
  exact sub_eq_zero.mp (complex_zero (fun x => F x - G x) (hF.sub hG) hi hz x hx)

/-- Practical consumer with separate absolute integrability and equality of the two actual transforms. -/
theorem eq_of_integral_eq (F G : ℝ → ℂ) (hF : ContinuousOn F (Ioi 0)) (hG : ContinuousOn G (Ioi 0))
    (hiF : ∀ p : ℝ, 0 < p → IntegrableOn (fun x => (Real.exp (-p * x ^ 2) : ℂ) * F x) (Ioi 0))
    (hiG : ∀ p : ℝ, 0 < p → IntegrableOn (fun x => (Real.exp (-p * x ^ 2) : ℂ) * G x) (Ioi 0))
    (hEq : ∀ p : ℝ, 0 < p → (∫ x in Ioi (0 : ℝ), (Real.exp (-p * x ^ 2) : ℂ) * F x) =
      ∫ x in Ioi (0 : ℝ), (Real.exp (-p * x ^ 2) : ℂ) * G x) :
    ∀ x : ℝ, 0 < x → F x = G x := by
  apply eq F G hF hG
  · intro p hp
    have h := (hiF p hp).sub (hiG p hp)
    change IntegrableOn (fun x => (Real.exp (-p * x ^ 2) : ℂ) * F x -
      (Real.exp (-p * x ^ 2) : ℂ) * G x) (Ioi 0) at h
    simpa only [mul_sub] using h
  · intro p hp
    simp_rw [mul_sub]
    rw [integral_sub (hiF p hp) (hiG p hp), hEq p hp, sub_self]

end DirichletWeylBound.GaussianTransformUniqueness
