module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortTransverseSeparation
open AdmissibleShortTransverseGeometry AdmissibleShortTransverseKernel AdmissibleShortTransverseTransform

/-- Actual residual-phase packet with both genuine cutoffs and modulus-square weight. -/
def raw {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (Ψ : Space → ℂ) (κ η : ℝ → ℂ)
    (P σ s T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (z : Space) : ℂ :=
  (Ψ z*(Real.exp (2*z 3):ℂ))*∫v : ℝ,
    CubicPhaseMellin.phaseProfile η P (x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)*CoshResidualPhase.shape v)*
      (κ v*(ShortPacketIdentity.centerPhase (-1) b v*
        AdmissibleShortFullLogGaussianPhysical.physical χ j l m σ s T Δ b (coordinates u r₁ r₂ a (z,v))))

/-- Exact reconstruction of the actual compact Gaussian coefficient; every scalar cutoff remains visible. -/
theorem raw_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (Ψ : Space → ℂ)
    {κ η : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hη : ContDiff ℝ ∞ η) {a₀ a₁ : ℝ} (ha₀ : 0<a₀) (heta : Function.support η ⊆ Icc a₀ a₁)
    {c s T Δ b x : ℝ} (hc : 0<c) (hx : 0<x)
    (hclip : ∀v∈tsupport κ,c ≤ CoshResidualPhase.shape v)
    (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T)
    (P σ u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (z : Space) :
    raw χ j l m Ψ κ η P σ s T Δ b u r₁ r₂ x a z=
      ∫y : ℝ, ShortMellinSeparation.character (x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)) y*
        ShortExponentialMultiplier.kernel η P y*density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y z := by
  let G : ℝ → ℂ := fun v => κ v*(ShortPacketIdentity.centerPhase (-1) b v*
    AdmissibleShortFullLogGaussianPhysical.physical χ j l m σ s T Δ b (coordinates u r₁ r₂ a (z,v)))
  have hp := (AdmissibleShortFullLogGaussianPhysical.contDiff_physical χ j l m σ hs hΔ hDT hb).comp
    ((contDiff_coordinates u r₁ r₂ a).comp ((contDiff_const (c := z)).prodMk contDiff_id))
  have hcenter : ContDiff ℝ ∞ (ShortPacketIdentity.centerPhase (-1) b) := by
    unfold ShortPacketIdentity.centerPhase
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have hg : Continuous G := (hκ.mul (hcenter.mul hp)).continuous
  have hgc : HasCompactSupport G := by
    change HasCompactSupport (κ*(fun v => ShortPacketIdentity.centerPhase (-1) b v*
      AdmissibleShortFullLogGaussianPhysical.physical χ j l m σ s T Δ b (coordinates u r₁ r₂ a (z,v))))
    exact hκc.mul_right
  have he := ShortMellinSeparation.integral_eq (hg.integrable_of_hasCompactSupport hgc) hη ha₀ heta
    (mul_pos hx (CubicPhaseMellin.ratio_pos (ProductMellin.expPoint_pos z))) (volume.ae_ne (0:ℝ)) P
  unfold raw
  change _*(∫v : ℝ, CubicPhaseMellin.phaseProfile η P
    ((x*CubicPhaseMellin.ratio (ProductMellin.expPoint z))*CoshResidualPhase.shape v)*G v)=_
  rw [he,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  have hi : (∫v : ℝ, ShortMellinSeparation.character (CoshResidualPhase.shape v) y*G v)=
      inner χ j l m κ c σ s T Δ b u r₁ r₂ a y z := by
    apply integral_congr_ae
    filter_upwards [] with v
    dsimp only [G]
    rw [CoshMellinSmoothCutoff.cutoff_phase_eq hc hclip]
    ring
  rw [hi,density]
  ring

end DirichletWeylBound.AdmissibleShortTransverseSeparation
