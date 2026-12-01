module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPrincipalTruncation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHCoreFMatch
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreF
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreFTailSpectrum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierCorePrincipalTruncation
open Complex Real Set MeasureTheory ProductMellin AnisotropicHMellin
open AdmissibleShortHGaussianNormalized

/-- The true single-carrier physical core spectrum before scalar truncation. -/
def full {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (σ b d D : ℝ) (ρ : Fin 4 → ℝ) : AnisotropicHMellin.Space → ℂ :=
  AnisotropicPhysicalKernel.spectrum (PhysicalProfileDyadic.scales k)
    (CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D) ρ
    (AdmissibleShortRetainedHProfile.phaseScale q v e k σ/(T^2/center q v.2 (PhysicalProfileDyadic.scales k)))

/-- The finite-y right principal integral of the actual selected carrier. -/
def finite {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (σ b d D c Y : ℝ) : ℂ :=
  AnisotropicPrincipal.principal χ (PhysicalProfileDyadic.scales k)
    (PhysicalPrincipalAmplitude.amplitude q (PhysicalProfileDyadic.scales k)
      (AdmissibleShortRetainedHProfile.phaseScale q v e k σ/(T^2/center q v.2 (PhysicalProfileDyadic.scales k)))
      (CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D))
    (fun _=>1+c) 1 Y

/-- Exact original H-core spectrum retains both Gaussian carriers with their plus sign. -/
lemma full_pair {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (σ d D : ℝ) (ρ : Fin 4 → ℝ) (t : AnisotropicHMellin.Space) :
    AdmissibleShortRetainedHCoreFMatch.spectrum χ T Δ M v e k σ d D ρ t=
      full χ T Δ M v e k σ T d D ρ t+full χ T Δ M v e k σ (-T) d D ρ t := by
  simp only [full,AnisotropicPhysicalKernel.spectrum,AdmissibleShortRetainedHCoreFMatch.spectrum,
    AdmissibleShortRetainedHCoreFMatch.synthesis,mul_add]

/-- Genuine full principal contribution equals its truncated physical principal plus
its literal omitted spectrum. All convergence hypotheses come from the selected core. -/
theorem split {d D : ℝ} (hd : 0<d) (hdD : d≤D) {q : ℕ} [NeZero q]
    (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T Δ σ b θ c Y : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
    (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (hT : 64*Real.pi≤T) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hσ : σ^2=1) (hbt : |b|=T)
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) (hθ : 0≤θ)
    (hU : ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k)) (hc : 0<c) :
    AnisotropicPrincipalProfile.error χ (full χ T Δ M v e k σ b d D (fun _=>1+c)) (fun _=>1+c)=
      finite χ T Δ M v e k σ b d D c Y+
      AnisotropicPrincipalProfile.error χ
        (CarrierRetainedCoreFTailSpectrum.spectrum χ T Δ M v e k σ b d D (fun _=>1+c) (Icc (-Y) Y)ᶜ) (fun _=>1+c) := by
  obtain ⟨C,hC,h⟩ := CarrierRetainedCoreF.exists_joint_mass hd hdD (fun _=>1+c)
  obtain ⟨hcont,hi,_,_⟩ := h χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  have hDT' : Δ≤T := by nlinarith
  exact PhysicalPrincipalTruncation.split hq χ hχ (PhysicalProfileDyadic.scales k)
    (PhysicalProfileDyadic.scales_pos k) _ _ c Y hc hcont hi.norm (fun t=>
      AdmissibleShortRetainedHCoreFMatch.integrable χ hT hΔ hDT' hbt.le hd hdD M v e k hk _)

end DirichletWeylBound.CarrierCorePrincipalTruncation
