module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicShear
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SmoothUnitShear
open PhaseIntegralShear
abbrev Space := EuclideanSpace ℝ (Fin 4)

/-- A fixed genuine smooth probability density, with unit spectral support. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
def density (y : ℝ) : ℂ := (bump.normed volume y : ℂ)

lemma contDiff_density : ContDiff ℝ ∞ density :=
  Complex.ofRealCLM.contDiff.comp bump.contDiff_normed

lemma support_density : Function.support density ⊆ Icc (-1) 1 := by
  intro y hy
  have h : y ∈ Function.support (bump.normed (volume : Measure ℝ)) := by
    intro h0
    exact hy (by simp [density,h0])
  rw [bump.support_normed_eq] at h
  have habs : |y| < 1 := by simpa [bump,Real.dist_eq] using h
  exact ⟨(abs_lt.mp habs).1.le,(abs_lt.mp habs).2.le⟩

lemma compact_density : HasCompactSupport density := by
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_density

lemma integral_density : (∫y : ℝ,density y)=1 := by
  change (∫y : ℝ,(bump.normed volume y : ℂ))=1
  rw [integral_complex_ofReal,bump.integral_normed]
  rfl

lemma integral_density_unit : (∫y in Icc (-1:ℝ) 1,density y)=1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_density
  · intro y hy
    by_contra hn
    exact hy (support_density hn)

/-- Exact smooth finite-y reconstruction of a genuine original spectrum; no delta mass. -/
def kernel (P : Space → ℂ) (V : ℝ) (t : Space) (y : ℝ) : ℂ :=
  (V:ℂ)*density y*P (translate t y)

lemma kernel_sheared (P : Space → ℂ) (V : ℝ) (t : Space) (y : ℝ) :
    kernel P V (translate t (-y)) y=(V:ℂ)*density y*P t := by
  simp [kernel,translate_translate]

/-- The actual anisotropic shear at U=1 is precisely the original spectrum. -/
theorem spectrum_eq (P : Space → ℂ) {V : ℝ} (hV : V≠0) (t : Space) :
    AnisotropicShear.spectrum (kernel P V) V 1 t=P t := by
  unfold AnisotropicShear.spectrum
  simp_rw [kernel_sheared]
  rw [integral_mul_const,integral_const_mul,integral_density_unit]
  have hv : (V:ℂ)≠0 := by exact_mod_cast hV
  field_simp

lemma continuous_kernel {P : Space → ℂ} (hP : Continuous P) (V : ℝ) :
    Continuous (fun p : Space×ℝ => kernel P V p.1 p.2) := by
  unfold kernel translate
  exact ((continuous_const.mul (contDiff_density.continuous.comp continuous_snd)).mul
    (hP.comp (continuous_fst.add (continuous_snd.smul continuous_const))))

/-- A finite shear preserves every polynomial transverse weight with an explicit constant. -/
theorem weighted_bound (P : Space → ℂ) (V : ℝ) (N : ℕ) {B : ℝ}
    (_hB : 0≤B) (hP : ∀t,(1+‖t‖)^N*‖P t‖≤B) (t : Space) {y : ℝ} (hy : |y|≤1) :
    (1+‖t‖)^N*‖kernel P V t y‖ ≤
      |V| *‖density y‖*((2*(1+‖direction‖))^N*B) := by
  have ht := norm_translate_le (translate t y) (-y)
  rw [translate_translate,add_neg_cancel,translate_zero,abs_neg] at ht
  have ht' : 1+‖t‖ ≤ (2*(1+‖direction‖))*(1+‖translate t y‖) := by
    have h0 : 0 ≤ (1+‖direction‖)*(1+‖translate t y‖) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hy h0]
  have hp := pow_le_pow_left₀ (by positivity : 0≤1+‖t‖) ht' N
  rw [mul_pow] at hp
  have hn := mul_le_mul_of_nonneg_right hp (norm_nonneg (P (translate t y)))
  have hb := mul_le_mul_of_nonneg_left (hP (translate t y))
    (by positivity : 0≤(2*(1+‖direction‖))^N)
  have hf : (1+‖t‖)^N*‖P (translate t y)‖ ≤ (2*(1+‖direction‖))^N*B := by
    calc
      _ ≤ ((2*(1+‖direction‖))^N*(1+‖translate t y‖)^N)*‖P (translate t y)‖ := hn
      _ = (2*(1+‖direction‖))^N*((1+‖translate t y‖)^N*‖P (translate t y)‖) := by ring
      _ ≤ _ := hb
  simp only [kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ = (|V| *‖density y‖)*((1+‖t‖)^N*‖P (translate t y)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)

end DirichletWeylBound.SmoothUnitShear
