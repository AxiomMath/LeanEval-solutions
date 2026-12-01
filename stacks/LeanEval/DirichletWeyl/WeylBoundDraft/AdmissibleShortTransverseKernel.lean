module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshMellinSmoothCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortTransverseKernel
open AdmissibleShortTransverseGeometry

/-- The true smooth v-localized Gaussian coefficient in normalized logarithmic H coordinates. -/
def inner {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (κ : ℝ → ℂ)
    (c σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (y : ℝ) (z : Space) : ℂ :=
  ∫v : ℝ, (κ v*CoshMellinSmoothCutoff.phase c b y v)*
    AdmissibleShortFullLogGaussianPhysical.physical χ j l m σ s T Δ b (coordinates u r₁ r₂ a (z,v))

lemma contDiff_inner_joint {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    {c s T Δ b : ℝ} (hc : 0<c) (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T)
    (σ u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (fun p : Space×ℝ => inner χ j l m κ c σ s T Δ b u r₁ r₂ a p.2 p.1) := by
  have hcoord : ContDiff ℝ ∞ (fun p : (Space×ℝ)×ℝ => coordinates u r₁ r₂ a (p.1.1,p.2)) :=
    (contDiff_coordinates u r₁ r₂ a).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hp := (AdmissibleShortFullLogGaussianPhysical.contDiff_physical χ j l m σ hs hΔ hDT hb).comp hcoord
  have hcphase : ContDiff ℝ ∞ (fun p : (Space×ℝ)×ℝ => CoshMellinSmoothCutoff.phase c b p.1.2 p.2) :=
    (CoshMellinSmoothCutoff.contDiff_joint_phase hc b).comp
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  exact JointSmoothIntegral.contDiff_integral_uniform_support volume
    (((hκ.comp contDiff_snd).mul hcphase).mul hp) hκc
    (fun p v hv => by simp [image_eq_zero_of_notMem_tsupport hv])

lemma contDiff_inner {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    {c s T Δ b : ℝ} (hc : 0<c) (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T)
    (σ u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (inner χ j l m κ c σ s T Δ b u r₁ r₂ a y) := by
  have h := (contDiff_inner_joint χ j l m hκ hκc hc hs hΔ hDT hb σ u r₁ r₂ a).comp
    (contDiff_id.prodMk (contDiff_const (c := y)))
  exact h

/-- The logarithmic clip disappears exactly from the literal original Gaussian coefficient. -/
lemma inner_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {κ : ℝ → ℂ} {c X : ℝ} (hc : 0<c) (hX : 0<X)
    (hκ : ∀v∈tsupport κ,c ≤ CoshResidualPhase.shape v)
    (σ s T Δ b Y₁ Y₂ y : ℝ) (a : Fin 3 → ℝ) (z : Space) :
    inner χ j l m κ c σ s T Δ b (Real.log X) (Real.log Y₁) (Real.log Y₂) a y z=
      ∫v : ℝ, (κ v*(ShortMellinSeparation.character (CoshResidualPhase.shape v) y*
        ShortPacketIdentity.centerPhase (-1) b v))*
        AdmissibleShortGaussianPhysical.physical χ j l m σ s T Δ b Y₁ Y₂
          (X/(ProductMellin.expPoint z 3)) (fun i => a i*ProductMellin.expPoint z i.castSucc) v := by
  apply integral_congr_ae
  filter_upwards [] with v
  rw [CoshMellinSmoothCutoff.cutoff_phase_eq hc hκ,physical_eq χ j l m σ s T Δ b Y₁ Y₂ v hX a z]

end DirichletWeylBound.AdmissibleShortTransverseKernel
