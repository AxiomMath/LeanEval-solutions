module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortExponentialMultiplier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierFJointContinuity
open AdmissibleShortTransverseGeometry AdmissibleShortTransverseKernel AdmissibleShortTransverseTransform

/-- Smooth dependence of the genuine scalar Mellin kernel on its frequency. -/
lemma contDiff_kernel {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) {u₀ u₁ : ℝ}
    (hs : Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁)) (P : ℝ) :
    ContDiff ℝ ∞ (ShortExponentialMultiplier.kernel η P) := by
  have hg := ExponentialPhaseMellin.contDiff_logAmplitude hη
  have hgs := ExponentialPhaseMellin.support_logAmplitude hs
  have hfun : ContDiff ℝ ∞ (fun p : ℝ×ℝ =>
      Complex.exp (I*((P*Real.exp p.2-p.1*p.2:ℝ):ℂ))*ExponentialPhaseMellin.logAmplitude η p.2) := by
    apply ContDiff.mul _ (hg.comp contDiff_snd)
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul contDiff_snd.exp).sub (contDiff_fst.mul contDiff_snd)))).cexp
  have hi := JointSmoothIntegral.contDiff_integral_uniform_support volume hfun (isCompact_Icc : IsCompact (Icc u₀ u₁))
    (fun y z hz => by rw [show ExponentialPhaseMellin.logAmplitude η z=0 from
      by_contradiction (fun hn => hz (hgs hn)),mul_zero])
  have he : ShortExponentialMultiplier.kernel η P=(fun y => (2*Real.pi:ℂ)⁻¹*
      ∫z : ℝ,Complex.exp (I*((P*Real.exp z-y*z:ℝ):ℂ))*ExponentialPhaseMellin.logAmplitude η z) := by
    funext y
    rw [ShortExponentialMultiplier.kernel,ExponentialPhaseMellin.spectrum_eq_F]
    rfl
  rw [he]
  exact contDiff_const.mul hi

lemma contDiff_density_joint {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) {κ : ℝ → ℂ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    {c s T Δ b : ℝ} (hc : 0<c) (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (σ u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (fun p : Space×ℝ => density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a p.2 p.1) := by
  have he : ContDiff ℝ ∞ (fun p : Space×ℝ => (Real.exp (2*p.1 3):ℂ)) := by
    apply Complex.ofRealCLM.contDiff.comp
    exact (contDiff_const.mul ((ProductMellin.contDiff_coordinate 3).comp contDiff_fst)).exp
  exact ((hΨ.comp contDiff_fst).mul he).mul
    (contDiff_inner_joint χ j l m hκ hκc hc hs hΔ hDT hb σ u r₁ r₂ a)

/-- The literal entire F is jointly continuous in transverse and scalar frequencies. -/
lemma continuous_transform {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) {κ η : ℝ → ℂ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hη : ContDiff ℝ ∞ η) {u₀ u₁ : ℝ}
    (hηs : Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁))
    {c s T Δ b : ℝ} (hc : 0<c) (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (amp : ℂ) (P σ u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (ρ : Fin 4 → ℝ) :
    Continuous (fun p : Space×ℝ => transform χ j l m Ψ κ η amp P c σ s T Δ b u r₁ r₂ a
      (ProductMellin.verticalLine ρ p.1) p.2) := by
  have hd := contDiff_density_joint χ j l m hΨ hκ hκc hc hs hΔ hDT hb σ u r₁ r₂ a
  have he : ContDiff ℝ ∞ (fun p : (Space×ℝ)×Space =>
      Complex.exp (-∑i,ProductMellin.verticalLine ρ p.1.1 i*(p.2 i:ℂ))) := by
    simp only [ProductMellin.verticalLine]
    apply ContDiff.cexp
    apply ContDiff.neg
    apply ContDiff.sum
    intro i _
    have ht : ContDiff ℝ ∞ (fun p : (Space×ℝ)×Space => p.1.1 i) :=
      (ProductMellin.contDiff_coordinate i).comp (contDiff_fst.comp contDiff_fst)
    have hz : ContDiff ℝ ∞ (fun p : (Space×ℝ)×Space => p.2 i) :=
      (ProductMellin.contDiff_coordinate i).comp contDiff_snd
    exact (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp ht).mul contDiff_const)).mul
      (Complex.ofRealCLM.contDiff.comp hz)
  have hi := JointSmoothIntegral.contDiff_integral_uniform_support volume
    (he.mul (hd.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))) hΨc
    (fun p z hz => by simp [density,image_eq_zero_of_notMem_tsupport hz])
  have hk : ContDiff ℝ ∞ (fun p : Space×ℝ => amp*ShortExponentialMultiplier.kernel η P p.2) :=
    contDiff_const.mul ((contDiff_kernel hη hηs P).comp contDiff_snd)
  exact (hk.mul hi).continuous

end DirichletWeylBound.CarrierFJointContinuity
