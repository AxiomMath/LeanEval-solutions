module

public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformCompactFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellin
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.UniformMellinDecay
open Complex Real MeasureTheory Set Filter ProductMellin
open scoped Topology ContDiff FourierTransform

variable {d : ℕ}

/-- Joint smoothness is for the actual exponential logarithmic pullback. -/
theorem contDiff_joint_logPullback {f : Space d → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : Space d × (Fin d → ℝ) => logPullback f p.2 p.1) := by
  unfold logPullback
  have hsum : ContDiff ℝ ∞ (fun p : Space d × (Fin d → ℝ) => ∑ i, p.2 i*p.1 i) :=
    ContDiff.sum (fun i _ => ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd).mul
      ((contDiff_coordinate i).comp contDiff_fst))
  exact hsum.neg.exp.smul (hf.comp (contDiff_expPoint.comp contDiff_fst))

/-- Compact real-part ranges give uniform rapid Fourier-normalized Mellin decay. -/
theorem uniform_spectrum_decay {f : Space d → ℂ} {a b : Fin d → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ K, ∀ t : Space d,
      (1+‖t‖)^N * ‖spectrum f σ t‖ ≤ C := by
  have hz (σ : Fin d → ℝ) (u : Space d)
      (hu : u ∉ box (fun i => -Real.log (b i)) (fun i => -Real.log (a i))) :
      logPullback f σ u = 0 := by
    by_contra hn
    exact hu (support_logPullback ha hs σ hn)
  obtain ⟨C,hC,hbound⟩ := UniformCompactFourier.uniform_fourier_decay
    (contDiff_joint_logPullback hf) (isCompact_box _ _) hK hz N
  refine ⟨C,hC,?_⟩
  intro σ hσ t
  rw [spectrum_eq_fourier]
  exact hbound σ hσ t

/-- Uniform rapid vertical decay for every compact set of real parts. -/
theorem uniform_vertical_decay {f : Space d → ℂ} {a b : Fin d → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ K, ∀ t : Space d,
      (1+‖t‖)^N * ‖verticalSpectrum f σ t‖ ≤ C := by
  obtain ⟨C,hC,hF⟩ := uniform_spectrum_decay hf ha hs hK N
  refine ⟨(1+2*π)^N*C,by positivity,?_⟩
  intro σ hσ t
  rw [verticalSpectrum_eq]
  have he : ‖t‖ = (2*π)*‖(2*π)⁻¹ • t‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<(2*π)⁻¹)]
    field_simp
  have hb : 1+‖t‖ ≤ (1+2*π)*(1+‖(2*π)⁻¹ • t‖) := by
    rw [he]
    nlinarith [norm_nonneg ((2*π)⁻¹ • t),Real.pi_pos]
  calc
    _ ≤ ((1+2*π)*(1+‖(2*π)⁻¹ • t‖))^N * ‖spectrum f σ ((2*π)⁻¹ • t)‖ := by gcongr
    _ = (1+2*π)^N * ((1+‖(2*π)⁻¹ • t‖)^N * ‖spectrum f σ ((2*π)⁻¹ • t)‖) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hF σ hσ _) (by positivity)

/-- The uniform strip estimate can be written as an actual inverse-power majorant. -/
theorem uniform_vertical_majorant {f : Space d → ℂ} {a b : Fin d → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (A N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ K, ∀ t : Space d,
      (1+‖t‖)^A * ‖verticalSpectrum f σ t‖ ≤ C/(1+‖t‖)^N := by
  obtain ⟨C,hC,hbound⟩ := uniform_vertical_decay hf ha hs hK (A+N)
  refine ⟨C,hC,?_⟩
  intro σ hσ t
  apply (le_div_iff₀ (by positivity : (0:ℝ)<(1+‖t‖)^N)).mpr
  calc
    _ = (1+‖t‖)^(A+N) * ‖verticalSpectrum f σ t‖ := by rw [pow_add]; ring
    _ ≤ _ := hbound σ hσ t

/-- A single integrable majorant works for all real parts in the compact range, even after a polynomial weight. -/
theorem uniform_integrable_majorant {f : Space d → ℂ} {a b : Fin d → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ Integrable (fun t : Space d => C/(1+‖t‖)^(d+1)) ∧
      ∀ σ ∈ K, ∀ t : Space d,
        (1+‖t‖)^A * ‖verticalSpectrum f σ t‖ ≤ C/(1+‖t‖)^(d+1) := by
  obtain ⟨C,hC,hbound⟩ := uniform_vertical_majorant hf ha hs hK A (d+1)
  refine ⟨C,hC,?_,hbound⟩
  have hi : Integrable (fun t : Space d => (1+‖t‖)^(-((d+1 : ℕ) : ℝ))) :=
    integrable_one_add_norm (by simp : (Module.finrank ℝ (Space d) : ℝ) < ((d+1 : ℕ) : ℝ))
  simpa only [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,div_eq_mul_inv] using hi.const_mul C

/-- Uniform coordinate-line majorants, useful on the horizontal boundaries of coordinate contour rectangles. -/
theorem uniform_coordinate_majorant {f : Space d → ℂ} {a b : Fin d → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (A N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ K, ∀ t : Space d, ∀ i : Fin d,
      (1+‖t‖)^A * ‖verticalSpectrum f σ t‖ ≤ C/(1+|t i|)^N := by
  obtain ⟨C,hC,hbound⟩ := uniform_vertical_majorant hf ha hs hK A N
  refine ⟨C,hC,?_⟩
  intro σ hσ t i
  apply (hbound σ hσ t).trans
  apply div_le_div_of_nonneg_left hC.le (by positivity)
  gcongr
  exact (Real.norm_eq_abs (t i)) ▸ PiLp.norm_apply_le t i

/-- The coordinate majorant can be chosen integrable independently of all remaining imaginary coordinates. -/
theorem uniform_integrable_coordinate_majorant {f : Space d → ℂ} {a b : Fin d → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ Integrable (fun y : ℝ => C/(1+|y|)^2) ∧
      ∀ σ ∈ K, ∀ t : Space d, ∀ i : Fin d,
        (1+‖t‖)^A * ‖verticalSpectrum f σ t‖ ≤ C/(1+|t i|)^2 := by
  obtain ⟨C,hC,hbound⟩ := uniform_coordinate_majorant hf ha hs hK A 2
  refine ⟨C,hC,?_,hbound⟩
  have hi : Integrable (fun y : ℝ => (1+‖y‖)^(-((2 : ℕ) : ℝ))) :=
    integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
  simpa only [Real.norm_eq_abs,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,div_eq_mul_inv] using hi.const_mul C

/-- Uniform polynomially weighted L1 bounds for the actual vertical Mellin integrals. -/
theorem uniform_weighted_integral {f : Space d → ℂ} {a b : Fin d → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) (A : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ σ ∈ K,
      Integrable (fun t : Space d => (1+‖t‖)^A * ‖verticalSpectrum f σ t‖) ∧
      (∫ t : Space d, (1+‖t‖)^A * ‖verticalSpectrum f σ t‖) ≤ B := by
  obtain ⟨C,hC,hg,hbound⟩ := uniform_integrable_majorant hf ha hs hK A
  have hn : 0 ≤ ∫ t : Space d, C/(1+‖t‖)^(d+1) := integral_nonneg (fun t => by positivity)
  refine ⟨(∫ t : Space d, C/(1+‖t‖)^(d+1))+1,by linarith,?_⟩
  intro σ hσ
  have hm : AEStronglyMeasurable (fun t : Space d => (1+‖t‖)^A * ‖verticalSpectrum f σ t‖) :=
    (((continuous_const.add continuous_norm).pow A).aestronglyMeasurable).mul
      (integrable_verticalSpectrum hf ha hs σ).aestronglyMeasurable.norm
  have hi := hg.mono' hm (Eventually.of_forall (fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hbound σ hσ t))
  refine ⟨hi,?_⟩
  exact (integral_mono hi hg (fun t => hbound σ hσ t)).trans (by linarith)

end DirichletWeylBound.UniformMellinDecay
