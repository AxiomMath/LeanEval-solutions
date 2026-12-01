module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhRetainedFamilyAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhHSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhRetainedSeriesSplit
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortSinhHProfile

/-- Genuine full H series of one original MINUS shell splits into its exact principal
right contour and its nonprincipal contour on any line strictly right of one-half. -/
theorem series_eq {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ σ r R : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(hr : 0<r)(hR : 0<R)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    (ρ τ : Fin 4→ℝ)(hρ : ∀i,1<ρ i)(hτ : ∀i,1/2<τ i) :
    SinhRetainedFamilyAssembly.series χ T Δ R r M v e k σ=
      AnisotropicPrincipalProfile.error χ (verticalSpectrum (profile χ T Δ R r M v e k σ) ρ) ρ+
      AnisotropicProfileError.error χ (AdmissibleShortHProfile.twist q true e)
        (verticalSpectrum (profile χ T Δ R r M v e k σ) τ) τ := by
  have hf := AdmissibleShortSinhHSpectrum.smooth χ hΔ hDT hσ hr hR M v e k
  have hs := AdmissibleShortSinhHSpectrum.support χ T Δ R r M v e k σ
  have ha (i : Fin 4) : 0<scales k i/2 := div_pos (scales_pos k i) (by norm_num)
  have hn := ProductMellinShift.integrable_integrand hq χ hχ (AdmissibleShortHProfile.twist q true e)
    hf ha hs ρ (fun i=>by linarith [hρ i])
  unfold ProductMellinShift.integrand at hn
  have ht := HSeriesMellin.integrable_principal_nonprincipal χ (AdmissibleShortHProfile.twist q true e)
    hf ha hs ρ hρ
  have hp : Integrable (fun t : Space 4=>verticalSpectrum (profile χ T Δ R r M v e k σ) ρ t*
      DualAllPrimes.principal χ (verticalLine ρ t)) := by
    convert ht.sub hn using 1
    funext t
    simp only [Pi.sub_apply,mul_add,add_sub_cancel_right]
  have he := ProductMellinShift.nonprincipal_integral_eq hq χ hχ (AdmissibleShortHProfile.twist q true e)
    hf ha hs ρ τ (fun i=>by linarith [hρ i]) hτ
  rw [SinhRetainedFamilyAssembly.series,HSeriesMellin.weighted_sum_eq_principal_nonprincipal χ
    (AdmissibleShortHProfile.twist q true e) hf ha hs ρ hρ]
  simp only [mul_add]
  rw [integral_add hp hn]
  change _=AnisotropicPrincipalProfile.error χ _ ρ+AnisotropicProfileError.error χ _ _ τ
  unfold AnisotropicPrincipalProfile.error AnisotropicProfileError.error
  rw [he]
  ring

end DirichletWeylBound.SinhRetainedSeriesSplit
