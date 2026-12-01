module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BandTailSquareRoot
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortExponentialMultiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.JointSmoothIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.ScalarMellinPhaseSup
open ShortExponentialMultiplier ExponentialPhaseMellin

/-- Smoothness of the literal scalar multiplier in its actual frequency. -/
lemma smooth {η : ℝ→ℂ}(hη : ContDiff ℝ ∞ η){u₀ u₁ : ℝ}
    (hs : Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁))(P : ℝ) :
    ContDiff ℝ ∞ (kernel η P) := by
  let H : ℝ×ℝ→ℂ := fun p=>Complex.exp (I*(ExponentialPhaseBound.phase P p.1 p.2:ℂ))*logAmplitude η p.2
  have hH : ContDiff ℝ ∞ H := by
    apply ContDiff.mul
    · apply Complex.contDiff_exp.comp
      apply ContDiff.mul contDiff_const
      apply Complex.ofRealCLM.contDiff.comp
      exact (contDiff_const.mul contDiff_snd.exp).sub (contDiff_fst.mul contDiff_snd)
    · exact (contDiff_logAmplitude hη).comp contDiff_snd
  have hz (y u : ℝ)(hu : u∉Icc u₀ u₁) : H (y,u)=0 := by
    have he : logAmplitude η u=0 := by
      by_contra hn
      exact hu (support_logAmplitude hs hn)
    simp only [H,he,mul_zero]
  have h := JointSmoothIntegral.contDiff_integral_uniform_support volume hH isCompact_Icc hz
  have he : kernel η P=fun y=>(2*Real.pi:ℂ)⁻¹*∫u : ℝ,H (y,u) := by
    funext y
    rw [kernel,spectrum_eq_F]
    rfl
  rw [he]
  exact contDiff_const.mul h

/-- A genuine scalar Mellin kernel gains the square root of its phase scale uniformly in every
frequency, by combining the low-frequency nonstationary tail with the stationary estimate. -/
theorem exists_bound {u₀ u₁ : ℝ}(hu : u₀<u₁) : ∃C : ℝ,0<C ∧
    ∀η : ℝ→ℂ,ContDiff ℝ ∞ η → Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) →
    ∀P y B : ℝ,1≤|P| → 0≤B →
    (∀j≤5,∀u∈Icc u₀ u₁,‖iteratedDeriv j (logAmplitude η) u‖≤B) →
    ‖kernel η P y‖≤C*B/Real.sqrt |P| := by
  obtain ⟨C₁,hC₁,h₁⟩ := ShortExponentialMultiplier.exists_sqrt_bound hu
  obtain ⟨C₂,hC₂,h₂⟩ := ShortExponentialMultiplier.exists_lower_tail 1 hu
  let c := Real.exp u₀/2
  have hc : 0<c := by dsimp [c];positivity
  refine ⟨C₁/Real.sqrt c+C₂,by positivity,?_⟩
  intro η hη hs P y B hP hB hj
  apply BandTailSquareRoot.bound hc hP hB hC₁.le hC₂.le
    (fun y=>h₁ η hη hs P y B hB hj)
  intro y hy
  have hy' : |y|≤Real.exp u₀*|P|/2 := by simpa only [c,div_mul_eq_mul_div] using hy
  have h := h₂ η hη hs P y B hP hB (fun j hj'=>hj j (by omega)) hy'
  simpa only [Nat.cast_one,Real.rpow_neg_one,div_eq_mul_inv] using h

end DirichletWeylBound.ScalarMellinPhaseSup
