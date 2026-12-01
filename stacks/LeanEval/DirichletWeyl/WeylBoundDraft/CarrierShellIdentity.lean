module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShellJointAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierJointPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseIntegralJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPacketConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierShellIdentity
open Complex Real Set MeasureTheory
open scoped ContDiff
open AdmissibleShortTransverseGeometry GaussianTransverseChart GaussianTransverseJointChart
open CarrierTransverseIntegralJets

/-- Exact shell rescaling of the original Gaussian plus both original phases. -/
lemma joint {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(G : Space→ℂ)(ψ κ : ℝ→ℂ)
    {r : ℝ}(hr : r≠0)(σ s T Δ b u r₁ r₂ x : ℝ)(a : Fin 3→ℝ)(p : Joint) :
    CarrierTransverseIntegralJets.joint χ j l m G (fun v=>ψ v*κ (v/r)) σ s T Δ b u r₁ r₂ x a (p.1,r*p.2)=
      Complex.exp (I*(CarrierJointPhase.phase σ x b r p:ℂ))*
        CarrierShellJointAmplitude.amplitude χ j l m G ψ κ r σ s T Δ b u r₁ r₂ a p := by
  have hp := CarrierPacketConsumer.factor_carrier σ (x*CubicPhaseMellin.ratio (ProductMellin.expPoint p.1)) b (r*p.2)
  simp only [CarrierTransverseIntegralJets.joint,CarrierTransverseAmplitudeJets.amplitude,
    CarrierTransversePhaseJets.phase,CarrierShellJointAmplitude.amplitude,CarrierShellJointAmplitude.cutoff,
    CarrierJointPhase.phase,CarrierResidualPhase.osc,mul_div_cancel_left₀ _ hr] at *
  linear_combination (ψ (r*p.2)*κ p.2*AdmissibleShortLocalizedJointJets.localized χ j l m G σ s T Δ b u r₁ r₂ a (p.1,r*p.2))*hp

lemma integrated {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(G : Space→ℂ)(ψ κ : ℝ→ℂ)
    {r : ℝ}(hr : 0<r)(σ s T Δ b u r₁ r₂ x : ℝ)(a : Fin 3→ℝ)(z : Space) :
    CarrierTransverseIntegralJets.integrated χ j l m G (fun v=>ψ v*κ (v/r)) σ s T Δ b u r₁ r₂ x a z=
      (r:ℂ)*(∫v : ℝ,Complex.exp (I*(CarrierJointPhase.phase σ x b r (z,v):ℂ))*
        CarrierShellJointAmplitude.amplitude χ j l m G ψ κ r σ s T Δ b u r₁ r₂ a (z,v)) := by
  have h := Measure.integral_comp_mul_left
    (fun v=>CarrierTransverseIntegralJets.joint χ j l m G (fun v=>ψ v*κ (v/r)) σ s T Δ b u r₁ r₂ x a (z,v)) r
  rw [abs_of_pos (inv_pos.mpr hr),Complex.real_smul] at h
  change (∫v : ℝ,CarrierTransverseIntegralJets.joint χ j l m G (fun v=>ψ v*κ (v/r)) σ s T Δ b u r₁ r₂ x a (z,r*v))=_ at h
  have he : (fun v=>CarrierTransverseIntegralJets.joint χ j l m G (fun v=>ψ v*κ (v/r)) σ s T Δ b u r₁ r₂ x a (z,r*v))=
      (fun v=>Complex.exp (I*(CarrierJointPhase.phase σ x b r (z,v):ℂ))*
        CarrierShellJointAmplitude.amplitude χ j l m G ψ κ r σ s T Δ b u r₁ r₂ a (z,v)) :=
    funext (fun v=>joint χ j l m G ψ κ hr.ne' σ s T Δ b u r₁ r₂ x a (z,v))
  rw [he] at h
  rw [h,←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hr.ne',Complex.ofReal_one,one_mul]
  rfl

end DirichletWeylBound.CarrierShellIdentity
