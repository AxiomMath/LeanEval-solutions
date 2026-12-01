module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCorePrincipalPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreNonprincipal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierCorePrincipalResidue
open Complex Real Set MeasureTheory ProductMellin AnisotropicHMellin
open AdmissibleShortHGaussianNormalized

/-- Every original principal residue stratum equals the genuine right-line core
spectrum functional. The equality retains the physical cutoff and both carriers. -/
theorem right_eq {d D : ℝ} (hd : 0<d) (hdD : d≤D) {q : ℕ} [NeZero q]
    (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T Δ σ c : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
    (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (hT : 64*Real.pi≤T) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hσ : σ^2=1)
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) (hc : 0<c) (hc2 : c<1/2) :
    ((2*Real.pi:ℝ)^4:ℂ)⁻¹*PrincipalResidueBound.residueSum χ
      (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ
        (AdmissibleShortRetainedHCore.core d D (T/center q v.2 (PhysicalProfileDyadic.scales k)))) c=
    AnisotropicPrincipalProfile.error χ
      (AdmissibleShortRetainedHCoreFMatch.spectrum χ T Δ M v e k σ d D (fun _=>1+c)) (fun _=>1+c) := by
  have hΔT : Δ≤T := by nlinarith
  let κ := AdmissibleShortRetainedHCore.core d D (T/center q v.2 (PhysicalProfileDyadic.scales k))
  have hκ := AdmissibleShortRetainedHCore.smooth_core d D (T/center q v.2 (PhysicalProfileDyadic.scales k))
  have hκc := AdmissibleShortRetainedHCore.compact_core d D (T/center q v.2 (PhysicalProfileDyadic.scales k))
  have hp := AdmissibleShortRetainedHSmooth.smooth χ hΔ hΔT hσ M v e k hκ hκc
  have hs := AdmissibleShortRetainedHSmooth.support χ T Δ M v e k σ κ
  unfold PrincipalResidueBound.residueSum
  rw [←PrincipalResidueAmbient.principal_full_expansion hq χ hχ hp (fun _=>by norm_num) hs hc hc2]
  change AnisotropicPrincipalProfile.error χ (verticalSpectrum (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) (fun _=>1+c)) (fun _=>1+c)=_
  rw [AdmissibleShortRetainedHCoreFMatch.vertical_eq χ hT hΔ hΔT hσ hd hdD M v e k hk]

/-- The precise principal term used by the original selected-family nonprincipal
bound is the right-line spectrum of the fixed actual core. -/
theorem selected_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T Δ σ c : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
    (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (hT : 64*Real.pi≤T) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hσ : σ^2=1)
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) (hc : 0<c) (hc2 : c<1/2) :
    SelectedCoreNonprincipal.principal χ T Δ M v e k σ c=
      AnisotropicPrincipalProfile.error χ
        (AdmissibleShortRetainedHCoreFMatch.spectrum χ T Δ M v e k σ
          (SelectedCarrierCoreParameters.inner AdmissibleShortRetainedHGeometry.upper)
          (SelectedCarrierCoreParameters.outer AdmissibleShortRetainedHGeometry.lower) (fun _=>1+c)) (fun _=>1+c) := by
  obtain ⟨hd,_,_,_,_,hdD⟩ := SelectedCarrierCoreParameters.geometry
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos
  exact right_eq hd hdD hq χ hχ T Δ σ c M K v e k hT hΔ hDT hσ hk hc hc2

end DirichletWeylBound.CarrierCorePrincipalResidue
