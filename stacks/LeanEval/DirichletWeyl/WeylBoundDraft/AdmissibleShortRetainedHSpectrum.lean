module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLogTransformLinearity
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinSpectrumFourthMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRetainedHSpectrum
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortRetainedHSmooth
open scoped ContDiff

lemma compact_carrier {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ b : ℝ)(κ : ℝ→ℂ) :
    HasCompactSupport (AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ b κ) :=
  CarrierTransverseRawJets.compact_original χ 0 0 0 (BroadUniformLogProfile.family.compact_value _) _ _ _ _ _ _ _ _ _ _

/-- Exact physical spectrum of both actual carriers, with one shared scalar and dilation factor. -/
lemma mellin_carriers {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4){κ : ℝ→ℂ}(hκ : ContDiff ℝ ∞ κ)(hκc : HasCompactSupport κ)(s : Fin 4→ℂ) :
    mellin (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) s=
      MellinScaling.factor (PhysicalProfileDyadic.scales k) s*
        (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
          (CompactLogMellin.transform (AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ T κ) s+
            CompactLogMellin.transform (AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ (-T) κ) s)) := by
  have hT : 0≤T := by linarith
  rw [mellin_eq χ hΔ hDT hσ M v e k hκ hκc]
  unfold logProfile
  rw [CompactLogTransformLinearity.transform_const_mul,
    CompactLogTransformLinearity.transform_add
      (smooth_carrier χ hΔ hDT (by simp [abs_of_nonneg hT]) M v e k σ hκ hκc).continuous
      (smooth_carrier χ hΔ hDT (by simp [abs_of_nonneg hT]) M v e k σ hκ hκc).continuous
      (compact_carrier χ T Δ M v e k σ T κ) (compact_carrier χ T Δ M v e k σ (-T) κ)]

/-- Direct match with the original scaled spectrum consumed by the root's weighted error bound. -/
lemma vertical_carriers {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4){κ : ℝ→ℂ}(hκ : ContDiff ℝ ∞ κ)(hκc : HasCompactSupport κ)(ρ : Fin 4→ℝ) :
    verticalSpectrum (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) ρ=
      MellinSpectrumFourthMass.scaled (PhysicalProfileDyadic.scales k)
        (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)) ρ
        (fun t=>CompactLogMellin.transform (AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ T κ) (verticalLine ρ t)+
          CompactLogMellin.transform (AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ (-T) κ) (verticalLine ρ t)) := by
  funext t
  exact mellin_carriers χ hΔ hDT hσ M v e k hκ hκc (verticalLine ρ t)

/-- The NEW retained H series genuinely admits the full sixteen-stratum principal residue formula. -/
lemma series_eq_residues {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ σ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4){κ : ℝ→ℂ}(hκ : ContDiff ℝ ∞ κ)(hκc : HasCompactSupport κ)
    {c : ℝ}(hc : 0<c)(hc1 : c<1/2)(τ : Fin 4→ℝ)(hτ : ∀i,1/2<τ i) :
    AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ κ=((2*π:ℝ)^4:ℂ)⁻¹*
      (PrincipalResidueBound.residueSum χ (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) c+
        ∫t : Space 4,verticalSpectrum (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) τ t*
          SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q false e) (verticalLine τ t)) :=
  WeightedHBound.sum_eq_residues hq χ hχ (AdmissibleShortHProfile.twist q false e)
    (smooth χ hΔ hDT hσ M v e k hκ hκc) (fun _=>by norm_num)
    (support χ T Δ M v e k σ κ) hc hc1 τ hτ

lemma integrable_nonprincipal {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ σ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4){κ : ℝ→ℂ}(hκ : ContDiff ℝ ∞ κ)(hκc : HasCompactSupport κ)
    (τ : Fin 4→ℝ)(hτ : ∀i,1/2<τ i) :
    Integrable (fun t : Space 4=>verticalSpectrum (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) τ t*
      SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q false e) (verticalLine τ t)) :=
  ProductMellinShift.integrable_integrand hq χ hχ (AdmissibleShortHProfile.twist q false e)
    (smooth χ hΔ hDT hσ M v e k hκ hκc) (fun _=>by norm_num)
    (support χ T Δ M v e k σ κ) τ hτ

/-- Exact principal/nonprincipal right-contour decomposition of the actual H series,
using precisely the error functionals in the quantitative spectrum consumers. -/
lemma series_eq_both_errors {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ σ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4){κ : ℝ→ℂ}(hκ : ContDiff ℝ ∞ κ)(hκc : HasCompactSupport κ)
    (τ : Fin 4→ℝ)(hτ : ∀i,1<τ i) :
    AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ κ=
      AnisotropicPrincipalProfile.error χ (verticalSpectrum (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) τ) τ+
      AnisotropicProfileError.error χ (AdmissibleShortHProfile.twist q false e)
        (verticalSpectrum (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) τ) τ := by
  let P := AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ
  have hf := smooth χ hΔ hDT hσ M v e k hκ hκc
  have hs := support χ T Δ M v e k σ κ
  have hn := integrable_nonprincipal hq χ hχ hΔ hDT hσ M v e k hκ hκc τ (fun i=>by linarith [hτ i])
  have ht := HSeriesMellin.integrable_principal_nonprincipal χ (AdmissibleShortHProfile.twist q false e)
    hf (fun _=>by norm_num) hs τ hτ
  have hp : Integrable (fun t : Space 4=>verticalSpectrum P τ t*DualAllPrimes.principal χ (verticalLine τ t)) := by
    convert ht.sub hn using 1
    funext t
    simp only [P,Pi.sub_apply,mul_add,add_sub_cancel_right]
  rw [AdmissibleShortRetainedHSeries.series,HSeriesMellin.weighted_sum_eq_principal_nonprincipal χ
    (AdmissibleShortHProfile.twist q false e) hf (fun _=>by norm_num) hs τ hτ]
  simp only [mul_add]
  rw [integral_add hp hn]
  unfold AnisotropicPrincipalProfile.error AnisotropicProfileError.error
  ring

end DirichletWeylBound.AdmissibleShortRetainedHSpectrum
