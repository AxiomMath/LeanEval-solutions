module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCoreScalarCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRemainder

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierPhysicalCorePhase
open AdmissibleShortTransverseGeometry CarrierCoreScalarCutoff

lemma scale (T u : ℝ) : Real.exp u*(T/Real.exp u)^2=T^2/Real.exp u := by
  field_simp

/-- Exact compact eta reconstruction of the original physical core. Only the residual
phase coefficient is divided by U; the actual Gaussian center exp u is unchanged. -/
theorem original_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (Ψ : Space → ℂ)
    {ψ : ℝ → ℂ} {d D δ lo hi T : ℝ} (hd : 0<d) (hdD : d≤D) (hδ : δ≤1)
    (hs : Function.support ψ⊆Icc (-δ) δ) (hlo : 0<lo) (hT : 0<T)
    (σ Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ)
    (hpar : ∀z∈Function.support Ψ,
      lo*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤hi*Real.exp u) :
    CarrierTransverseRemainder.original χ j l m Ψ (physical ψ d D (T/Real.exp u))
      σ T Δ b u r₁ r₂ x a=
    AdmissibleShortTransverseSeparation.raw χ j l m Ψ (physical ψ d D (T/Real.exp u))
      (ResidualScalarCutoff.cutoff d (2*D) lo hi) (2*Real.pi*σ*(T^2/Real.exp u))
      σ (-1) T Δ b u r₁ r₂ (x/(T^2/Real.exp u)) a := by
  funext z
  by_cases hz : Ψ z=0
  · simp [CarrierTransverseRemainder.original,AdmissibleShortTransverseSeparation.raw,hz]
  rw [CarrierTransverseRemainder.original_eq]
  unfold AdmissibleShortTransverseSeparation.raw
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  by_cases hv : physical ψ d D (T/Real.exp u) v=0
  · simp [CarrierTransverseRemainder.integrand,hv]
  have hxu := Real.exp_pos u
  have hu0 : 0<T^2/Real.exp u := by positivity
  have hξ : (x/Real.exp u)*CubicPhaseMellin.ratio (ProductMellin.expPoint z)∈Icc lo hi := by
    obtain ⟨hl,hu⟩ := hpar z hz
    constructor
    · have h := (le_div_iff₀ hxu).mpr hl
      convert h using 1; ring
    · have h := (div_le_iff₀ hxu).mpr hu
      convert h using 1; ring
  have he := exact_phase hd hdD (by positivity : 0<T/Real.exp u) hδ hs hxu hu0
    (scale T u) hlo hξ hv σ
  have harg : (Real.exp u/(T^2/Real.exp u))*((x/Real.exp u)*CubicPhaseMellin.ratio (ProductMellin.expPoint z))=
      (x/(T^2/Real.exp u))*CubicPhaseMellin.ratio (ProductMellin.expPoint z) := by field_simp
  have hcoef : σ*Real.exp u*((x/Real.exp u)*CubicPhaseMellin.ratio (ProductMellin.expPoint z))=
      σ*(x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)) := by field_simp
  rw [harg,hcoef] at he
  rw [he]
  unfold CarrierTransverseRemainder.integrand
  ring

end DirichletWeylBound.CarrierPhysicalCorePhase
