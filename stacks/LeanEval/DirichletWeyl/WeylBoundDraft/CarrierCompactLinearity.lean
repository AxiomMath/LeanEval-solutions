module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransversePointwise
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCorePartition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierCompactLinearity
open AdmissibleShortTransverseGeometry CarrierTransverseRemainder

lemma original_add {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (Ψ : Space → ℂ) {κ₁ κ₂ : ℝ → ℂ} (hκ₁ : ContDiff ℝ ∞ κ₁) (hκ₂ : ContDiff ℝ ∞ κ₂)
    (hc₁ : HasCompactSupport κ₁) (hc₂ : HasCompactSupport κ₂)
    (σ : ℝ) {T Δ b : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) :
    original χ j l m Ψ (fun v => κ₁ v+κ₂ v) σ T Δ b u r₁ r₂ x a=
      fun z => original χ j l m Ψ κ₁ σ T Δ b u r₁ r₂ x a z+
        original χ j l m Ψ κ₂ σ T Δ b u r₁ r₂ x a z := by
  funext z
  simp_rw [original_eq]
  rw [←mul_add,←integral_add
    (integrable_integrand χ j l m hκ₁ hc₁ σ hΔ hDT hb u r₁ r₂ x a z)
    (integrable_integrand χ j l m hκ₂ hc₂ σ hΔ hDT hb u r₁ r₂ x a z)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  dsimp [integrand]
  ring

lemma compact_split {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (Ψ : Space → ℂ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (d D R σ : ℝ) {T Δ b : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) :
    original χ j l m Ψ (fun v => ψ v*(1-CarrierCorePartition.core d D (v/R))) σ T Δ b u r₁ r₂ x a=
      fun z => original χ j l m Ψ (fun v => ψ v*CarrierCorePartition.low d (v/R)) σ T Δ b u r₁ r₂ x a z+
        original χ j l m Ψ (fun v => ψ v*CarrierCorePartition.high D (v/R)) σ T Δ b u r₁ r₂ x a z := by
  have he : (fun v => ψ v*(1-CarrierCorePartition.core d D (v/R)))=
      (fun v => ψ v*CarrierCorePartition.low d (v/R)+ψ v*CarrierCorePartition.high D (v/R)) := by
    funext v
    unfold CarrierCorePartition.core CarrierCorePartition.low CarrierCorePartition.high
    ring
  rw [he]
  exact original_add χ j l m Ψ (hψ.mul ((CarrierCorePartition.smooth_low d).comp (by fun_prop)))
    (hψ.mul ((CarrierCorePartition.smooth_high D).comp (by fun_prop))) hψc.mul_right hψc.mul_right
    σ hΔ hDT hb u r₁ r₂ x a

lemma norm_original {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (Ψ : Space → ℂ) (κ : ℝ → ℂ) (σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (z : Space) :
    ‖original χ j l m Ψ κ σ T Δ b u r₁ r₂ x a z‖=
      (‖Ψ z‖*Real.exp (2*z 3))*‖∫v : ℝ,κ v*
        CoshResidualPhase.factor (σ*(x*CubicPhaseMellin.ratio (ProductMellin.expPoint z))) v*
        (ShortPacketIdentity.centerPhase (-1) b v*AdmissibleShortGaussianPhysical.physical χ j l m σ (-1)
          T Δ b (Real.exp r₁) (Real.exp r₂) (Real.exp (u+z 3)) (GaussianTransverseChart.scaled a z) v)‖ := by
  rw [original_eq,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  unfold integrand
  simp_rw [CarrierTransversePointwise.physical_eq]

end DirichletWeylBound.CarrierCompactLinearity
