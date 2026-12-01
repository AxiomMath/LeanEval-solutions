module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketIdentity
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLogMellinVanDerCorput

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortLogMellinConsumer
open AdmissibleShortPacketEnvelope

lemma carrier_factor (b y v : ℝ) :
    Complex.exp ((CoshLogMellinPhase.phase (-b) y v:ℂ)*I) =
      ShortPacketIdentity.centerPhase (-1) b v *
        Complex.exp (I*((y*Real.log (CoshResidualPhase.shape v):ℝ):ℂ)) := by
  unfold CoshLogMellinPhase.phase ShortPacketIdentity.centerPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The true corrected demodulated packet satisfies the logarithmic stationary estimate. -/
theorem exists_bound (l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ b y₁ y₂ y R u v : ℝ),
      1≤Δ →Δ^2≤T →|b|=T →0<y₁ →0<y₂ →y≠0 →0<R →R≤1 →u<v →
      (∀ w ∈ uIcc u v, w≠0 ∧ |w|≤R) →
      ‖∫ w in u..v, Complex.exp ((CoshLogMellinPhase.phase (-b) y w:ℂ)*I)*
        normalizedJet χ 0 l m (-1) T Δ b y₁ y₂ w‖ ≤ C*R/Real.sqrt |y| := by
  obtain ⟨V,hV,hv⟩ := AdmissibleShortPacketDecay.exists_variation_bound l m
  refine ⟨16*V*Real.cosh 1,by positivity,?_⟩
  intro q χ T Δ b y₁ y₂ y R u v hΔ hDT hb hy₁ hy₂ hy hR hR1 huv hinterval
  have hsign : (-1:ℝ)^2=1 := by norm_num
  have hDT' : Δ≤T := by nlinarith
  obtain ⟨hvb,hi,hiv⟩ := hv χ (-1) T Δ b y₁ y₂ hsign hΔ hDT hb hy₁ hy₂
  have hsmooth := AdmissibleShortPacketDerivatives.smooth_normalized χ l m hsign hΔ hDT' hb.le hy₁ hy₂
  have h := CoshLogMellinVanDerCorput.interval_bound (T := -b) hy hR hR1 huv hinterval
    (hsmooth.of_le (by simp)) hi hvb
  calc
    _ ≤ 8*(2*|y|/(Real.cosh 1^2*R^2))^(-1/2:ℝ)*
        (V+∫ w : ℝ, ‖deriv (normalizedJet χ 0 l m (-1) T Δ b y₁ y₂) w‖) := h
    _ ≤ 8*(2*|y|/(Real.cosh 1^2*R^2))^(-1/2:ℝ)*(V+V) := by gcongr
    _ ≤ 8*(Real.cosh 1*R/Real.sqrt |y|)*(V+V) := by
      gcongr
      exact CoshLogMellinVanDerCorput.decay_factor hy hR
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortLogMellinConsumer
