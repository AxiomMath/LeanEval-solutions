module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseSeparation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierLargeQConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierTransverseRemainder
open AdmissibleShortTransverseGeometry

/-- The original exponential packet: eta is identically one, and the physical phase
normalization is exactly P=2*pi*sigma. No compact eta has been silently removed. -/
def original {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (Ψ : Space → ℂ)
    (κ : ℝ → ℂ) (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (z : Space) : ℂ :=
  AdmissibleShortTransverseSeparation.raw χ j l m Ψ κ (fun _ => 1) (2*Real.pi*σ)
    σ (-1) T Δ b u r₁ r₂ x a z

/-- Literal total minus annular core, before any Mellin transformation. -/
def remainder {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (Ψ : Space → ℂ)
    (κtotal κcore : ℝ → ℂ) (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (z : Space) : ℂ :=
  original χ j l m Ψ κtotal σ T Δ b u r₁ r₂ x a z-
    original χ j l m Ψ κcore σ T Δ b u r₁ r₂ x a z

/-- The genuine physical integrand, with the signed residual and carrier retained. -/
def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (κ : ℝ → ℂ)
    (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (z : Space) (v : ℝ) : ℂ :=
  κ v*CoshResidualPhase.factor (σ*(x*CubicPhaseMellin.ratio (ProductMellin.expPoint z))) v*
    (ShortPacketIdentity.centerPhase (-1) b v*
      AdmissibleShortFullLogGaussianPhysical.physical χ j l m σ (-1) T Δ b
        (coordinates u r₁ r₂ a (z,v)))

lemma original_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (Ψ : Space → ℂ)
    (κ : ℝ → ℂ) (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (z : Space) :
    original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a z=
      (Ψ z*(Real.exp (2*z 3):ℂ))*∫v : ℝ,integrand χ j l m κ σ T Δ b u r₁ r₂ x a z v := by
  unfold original AdmissibleShortTransverseSeparation.raw
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  have he : CubicPhaseMellin.phaseProfile (fun _ => 1) (2*Real.pi*σ)
      (x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)*CoshResidualPhase.shape v)=
      CoshResidualPhase.factor (σ*(x*CubicPhaseMellin.ratio (ProductMellin.expPoint z))) v := by
    simp only [CubicPhaseMellin.phaseProfile,one_mul,CoshResidualPhase.factor]
    congr 2
    push_cast
    ring
  rw [he]
  unfold integrand
  ring

lemma integrable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (σ : ℝ) {T Δ b : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (z : Space) :
    Integrable (integrand χ j l m κ σ T Δ b u r₁ r₂ x a z) := by
  have hp := (AdmissibleShortFullLogGaussianPhysical.contDiff_physical χ j l m σ
    (by norm_num : (-1:ℝ)^2=1) hΔ hDT hb).comp
      ((contDiff_coordinates u r₁ r₂ a).comp ((contDiff_const (c := z)).prodMk contDiff_id))
  have hc : ContDiff ℝ ∞ (ShortPacketIdentity.centerPhase (-1) b) := by
    unfold ShortPacketIdentity.centerPhase
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hf : ContDiff ℝ ∞ (CoshResidualPhase.factor (σ*(x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)))) := by
    unfold CoshResidualPhase.factor
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul CoshResidualPhase.contDiff_shape))).cexp
  have hcont : Continuous (integrand χ j l m κ σ T Δ b u r₁ r₂ x a z) :=
    ((hκ.mul hf).mul (hc.mul hp)).continuous
  exact hcont.integrable_of_hasCompactSupport (hκc.mul_right.mul_right)

/-- The exact remainder is the integral of the actual cutoff difference whenever the two
original terms are integrable; this also applies to a separately proved exterior tail. -/
lemma remainder_eq_of_integrable {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (Ψ : Space → ℂ) (κtotal κcore : ℝ → ℂ) (σ T Δ b u r₁ r₂ x : ℝ)
    (a : Fin 3 → ℝ) (z : Space)
    (ht : Integrable (integrand χ j l m κtotal σ T Δ b u r₁ r₂ x a z))
    (hc : Integrable (integrand χ j l m κcore σ T Δ b u r₁ r₂ x a z)) :
    remainder χ j l m Ψ κtotal κcore σ T Δ b u r₁ r₂ x a z=
      (Ψ z*(Real.exp (2*z 3):ℂ))*∫v : ℝ,
        integrand χ j l m (κtotal-κcore) σ T Δ b u r₁ r₂ x a z v := by
  rw [remainder,original_eq,original_eq,←mul_sub,←integral_sub ht hc]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  dsimp [integrand]
  ring

lemma reconstruct {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (Ψ : Space → ℂ)
    (κtotal κcore : ℝ → ℂ) (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (z : Space) :
    original χ j l m Ψ κtotal σ T Δ b u r₁ r₂ x a z=
      original χ j l m Ψ κcore σ T Δ b u r₁ r₂ x a z+
        remainder χ j l m Ψ κtotal κcore σ T Δ b u r₁ r₂ x a z := by
  unfold remainder
  ring

end DirichletWeylBound.CarrierTransverseRemainder
