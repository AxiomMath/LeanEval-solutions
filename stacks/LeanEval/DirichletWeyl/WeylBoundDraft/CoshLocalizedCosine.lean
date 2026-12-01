module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLocalizedBounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform ComplexConjugate
namespace DirichletWeylBound.CoshLocalizedCosine
open CoshNormalForm CoshStationaryPhase CoshLocalizedBounds

def oscillatory (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ v : ℝ, (cutoff v : ℂ) * g v * Complex.exp (I * x * Real.cosh v)

def phaseFactor (x : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi / x) : ℂ) * Complex.exp (I * (x + Real.pi / 4))

lemma phaseFactor_eq (x : ℝ) : phaseFactor x =
    Complex.exp (I*x) * ((Real.sqrt (2 * Real.pi / x) : ℂ) * Complex.exp (I*Real.pi/4)) := by
  unfold phaseFactor
  rw [show I * ((x : ℂ) + Real.pi/4) = I*x + I*Real.pi/4 by ring, Complex.exp_add]
  ring

lemma integrable_oscillatory {g : ℝ → ℂ} (hg : Continuous g) (x : ℝ) :
    Integrable (fun v : ℝ => (cutoff v : ℂ) * g v * Complex.exp (I*x*Real.cosh v)) := by
  have hc : Continuous (fun v : ℝ => (cutoff v : ℂ) * g v * Complex.exp (I*x*Real.cosh v)) :=
    ((Complex.continuous_ofReal.comp cutoff.continuous).mul hg).mul (by fun_prop)
  have hs : HasCompactSupport (fun v : ℝ => (cutoff v : ℂ)) :=
    cutoff.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  exact hc.integrable_of_hasCompactSupport hs.mul_right.mul_right

lemma exists_oscillatory_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℝ → ℂ), ContDiff ℝ ∞ g → ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ 4, ∀ v, ‖iteratedFDeriv ℝ i g v‖ ≤ B) → ∀ x : ℝ, 0 < x →
        ‖oscillatory g x - phaseFactor x * g 0‖ ≤ C * B * x ^ (-3/2 : ℝ) := by
  obtain ⟨A, hA, hAb⟩ := exists_localized_secondMoment_bound
  let K : ℝ := Real.sqrt (2 * Real.pi) * (2 * Real.pi ^ 2)
  refine ⟨K*A, by dsimp [K]; positivity, fun g hg B hB hb x hx => ?_⟩
  rw [oscillatory, integral_localized_phase, phaseFactor_eq, mul_assoc, ← mul_sub, norm_mul,
    Complex.norm_exp_I_mul_ofReal, one_mul]
  have hz : localizedSchwartz g hg 0 = g 0 := localized_zero g
  rw [← hz]
  apply (stationary_remainder_rpow (localizedSchwartz g hg) hx).trans
  calc
    _ ≤ K * x ^ (-3/2 : ℝ) * (A*B) :=
      mul_le_mul_of_nonneg_left (hAb g hg B hB hb) (by dsimp [K]; positivity)
    _ = _ := by ring

lemma oscillatory_conj (g : ℝ → ℂ) (x : ℝ) :
    conj (oscillatory (fun v => conj (g v)) x) = oscillatory g (-x) := by
  rw [oscillatory, ← integral_conj, oscillatory]
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, ← Complex.exp_conj,
    Complex.conj_I, Complex.ofReal_neg]
  congr 1
  congr 1
  ring

lemma phaseFactor_add_conj (x : ℝ) : phaseFactor x + conj (phaseFactor x) =
    2 * (Real.sqrt (2*Real.pi/x) : ℂ) * (Real.cos (x+Real.pi/4) : ℂ) := by
  unfold phaseFactor
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, map_add, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  have he : ((x : ℂ) + Real.pi/4)*I = I*((x : ℂ)+Real.pi/4) := by ring
  rw [he]
  have he' : -I*((x : ℂ)+Real.pi/4) = -(I*((x : ℂ)+Real.pi/4)) := by ring
  rw [he', show -((x : ℂ)+Real.pi/4)*I = -(I*((x : ℂ)+Real.pi/4)) by ring]
  ring

lemma cosine_eq (g : ℝ → ℂ) (hg : Continuous g) (x : ℝ) :
    (∫ v : ℝ, (cutoff v : ℂ) * g v * (Real.cos (x*Real.cosh v) : ℂ)) =
      (1/2 : ℂ) * (oscillatory g x + oscillatory g (-x)) := by
  rw [oscillatory, oscillatory, ← integral_add (integrable_oscillatory hg x)
    (integrable_oscillatory hg (-x)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [Complex.ofReal_cos, Complex.cos]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg]
  have h₁ : (x : ℂ)*Real.cosh v*I = I*x*Real.cosh v := by ring
  have h₂ : -((x : ℂ)*Real.cosh v)*I = I*(-x)*Real.cosh v := by ring
  rw [h₁,h₂]
  ring

lemma exists_cosine_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℝ → ℂ), ContDiff ℝ ∞ g → ∀ B : ℝ, 0 ≤ B →
      (∀ i ≤ 4, ∀ v, ‖iteratedFDeriv ℝ i g v‖ ≤ B) → ∀ x : ℝ, 0 < x →
        ‖(∫ v : ℝ, (cutoff v : ℂ) * g v * (Real.cos (x*Real.cosh v) : ℂ)) -
          (Real.sqrt (2*Real.pi/x) : ℂ) * (Real.cos (x+Real.pi/4) : ℂ) * g 0‖ ≤
            C * B * x ^ (-3/2 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := exists_oscillatory_bound
  refine ⟨C, hC, fun g hg B hB hgb x hx => ?_⟩
  have hp := hb g hg B hB hgb x hx
  have hgc : ContDiff ℝ ∞ (fun v => conj (g v)) := Complex.conjCLE.contDiff.comp hg
  have hgbc (i : ℕ) (hi : i ≤ 4) (v : ℝ) :
      ‖iteratedFDeriv ℝ i (fun v => conj (g v)) v‖ ≤ B := by
    change ‖iteratedFDeriv ℝ i (Complex.conjLIE ∘ g) v‖ ≤ B
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left]
    exact hgb i hi v
  have hm := hb (fun v => conj (g v)) hgc B hB hgbc x hx
  rw [← Complex.norm_conj, map_sub, oscillatory_conj, map_mul, Complex.conj_conj] at hm
  rw [cosine_eq g hg.continuous x]
  have he : (1/2 : ℂ) * (oscillatory g x + oscillatory g (-x)) -
      (Real.sqrt (2*Real.pi/x) : ℂ) * (Real.cos (x+Real.pi/4) : ℂ) * g 0 =
      (1/2 : ℂ) * ((oscillatory g x - phaseFactor x * g 0) +
        (oscillatory g (-x) - conj (phaseFactor x) * g 0)) := by
    have hh := congrArg (fun z : ℂ => z * g 0) (phaseFactor_add_conj x)
    linear_combination (1/2 : ℂ) * hh
  rw [he, norm_mul]
  have hn : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  rw [hn]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 1/2)).trans
  nlinarith

lemma integral_even_eq_two_Ioi {f : ℝ → ℂ} (hf : Integrable f)
    (he : ∀ v : ℝ, f (-v) = f v) :
    (∫ v : ℝ, f v) = 2 * ∫ v in Ioi (0 : ℝ), f v := by
  have h := integral_comp_neg_Ioi 0 f
  simp only [neg_zero] at h
  rw [show (fun v => f (-v)) = f from funext he] at h
  have ha := intervalIntegral.integral_Iic_add_Ioi (b := 0) hf.integrableOn hf.integrableOn
  rw [← h] at ha
  linear_combination -ha

end DirichletWeylBound.CoshLocalizedCosine
