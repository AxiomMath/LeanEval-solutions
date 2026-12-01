module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCorePrincipalTruncation
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalRightLinearity
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalSpectrumIntegrable

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierCorePrincipalPair
open Complex Real Set MeasureTheory ProductMellin AnisotropicHMellin
open AdmissibleShortHGaussianNormalized CarrierCorePrincipalTruncation

/-- Full selected carrier spectra are integrable before any principal multiplication. -/
lemma integrable_full {d D : ℝ} (hd : 0<d) (hdD : d≤D) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T Δ σ b θ : ℝ) (ρ : Fin 4 → ℝ)
    (M K : ℕ) (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (hT : 64*Real.pi≤T) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hσ : σ^2=1) (hbt : |b|=T)
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) (hθ : 0≤θ)
    (hU : ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k)) :
    Integrable (full χ T Δ M v e k σ b d D ρ) := by
  obtain ⟨C,hC,h⟩ := CarrierRetainedCoreF.exists_joint_mass hd hdD ρ
  obtain ⟨hcont,hi,_,_⟩ := h χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  exact PhysicalSpectrumIntegrable.full _ (PhysicalProfileDyadic.scales_pos k) _ ρ _ hcont hi.norm

/-- The genuine original two-carrier principal contribution is the sum of the
finite-y physical terms and both actual omitted spectra. -/
theorem split {d D : ℝ} (hd : 0<d) (hdD : d≤D) {q : ℕ} [NeZero q]
    (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T Δ σ θ c Y : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
    (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (hT : 64*Real.pi≤T) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hσ : σ^2=1)
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) (hθ : 0≤θ)
    (hU : ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k)) (hc : 0<c) :
    AnisotropicPrincipalProfile.error χ
      (AdmissibleShortRetainedHCoreFMatch.spectrum χ T Δ M v e k σ d D (fun _=>1+c)) (fun _=>1+c)=
      (finite χ T Δ M v e k σ T d D c Y+finite χ T Δ M v e k σ (-T) d D c Y)+
      (AnisotropicPrincipalProfile.error χ
        (CarrierRetainedCoreFTailSpectrum.spectrum χ T Δ M v e k σ T d D (fun _=>1+c) (Icc (-Y) Y)ᶜ) (fun _=>1+c)+
      AnisotropicPrincipalProfile.error χ
        (CarrierRetainedCoreFTailSpectrum.spectrum χ T Δ M v e k σ (-T) d D (fun _=>1+c) (Icc (-Y) Y)ᶜ) (fun _=>1+c)) := by
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hplus : |T|=T := abs_of_pos hT0
  have hminus : |-T|=T := by rw [abs_neg,hplus]
  have heq : AdmissibleShortRetainedHCoreFMatch.spectrum χ T Δ M v e k σ d D (fun _=>1+c)=
      full χ T Δ M v e k σ T d D (fun _=>1+c)+full χ T Δ M v e k σ (-T) d D (fun _=>1+c) :=
    funext (fun t=>full_pair χ T Δ M v e k σ d D _ t)
  rw [heq,PrincipalRightLinearity.add hq χ hχ hc _ _
    (integrable_full hd hdD χ T Δ σ T θ _ M K v e k hT hΔ hDT hσ hplus hk hθ hU)
    (integrable_full hd hdD χ T Δ σ (-T) θ _ M K v e k hT hΔ hDT hσ hminus hk hθ hU),
    CarrierCorePrincipalTruncation.split hd hdD hq χ hχ T Δ σ T θ c Y M K v e k hT hΔ hDT hσ hplus hk hθ hU hc,
    CarrierCorePrincipalTruncation.split hd hdD hq χ hχ T Δ σ (-T) θ c Y M K v e k hT hΔ hDT hσ hminus hk hθ hU hc]
  ring

end DirichletWeylBound.CarrierCorePrincipalPair
