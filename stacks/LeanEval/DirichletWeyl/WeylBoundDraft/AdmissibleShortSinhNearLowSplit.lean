module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearHSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhNearLowSplit
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortSinhNearHProfile

/-- The literal original j=0 masked low H series equals its complete principal right
contour plus the nonprincipal contour on any line strictly right of one-half. -/
theorem series_eq {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ R : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hR : 0<R)(L : ℝ)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    (ρ τ : Fin 4→ℝ)(hρ : ∀i,1<ρ i)(hτ : ∀i,1/2<τ i) :
    (∑' n : GlobalHSeries.Index, HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q true e)
      (low χ T Δ R L M v e k) n)=
      AnisotropicPrincipalProfile.error χ (verticalSpectrum (low χ T Δ R L M v e k) ρ) ρ+
      AnisotropicProfileError.error χ (AdmissibleShortHProfile.twist q true e)
        (verticalSpectrum (low χ T Δ R L M v e k) τ) τ := by
  have hf := AdmissibleShortSinhNearHSpectrum.smooth χ hΔ hDT hR L M v e k
  have hs := AdmissibleShortSinhNearHSpectrum.support χ T Δ R L M v e k
  have ha (i : Fin 4) : 0<scales k i/2 := div_pos (scales_pos k i) (by norm_num)
  have hn := ProductMellinShift.integrable_integrand hq χ hχ (AdmissibleShortHProfile.twist q true e)
    hf ha hs ρ (fun i=>by linarith [hρ i])
  unfold ProductMellinShift.integrand at hn
  have ht := HSeriesMellin.integrable_principal_nonprincipal χ (AdmissibleShortHProfile.twist q true e)
    hf ha hs ρ hρ
  have hp : Integrable (fun t : Space 4=>verticalSpectrum (low χ T Δ R L M v e k) ρ t*
      DualAllPrimes.principal χ (verticalLine ρ t)) := by
    convert ht.sub hn using 1
    funext t
    simp only [Pi.sub_apply,mul_add,add_sub_cancel_right]
  have he := ProductMellinShift.nonprincipal_integral_eq hq χ hχ (AdmissibleShortHProfile.twist q true e)
    hf ha hs ρ τ (fun i=>by linarith [hρ i]) hτ
  rw [HSeriesMellin.weighted_sum_eq_principal_nonprincipal χ
    (AdmissibleShortHProfile.twist q true e) hf ha hs ρ hρ]
  simp only [mul_add]
  rw [integral_add hp hn]
  change _=AnisotropicPrincipalProfile.error χ _ ρ+AnisotropicProfileError.error χ _ _ τ
  unfold AnisotropicPrincipalProfile.error AnisotropicProfileError.error
  rw [he]
  ring

end DirichletWeylBound.AdmissibleShortSinhNearLowSplit
