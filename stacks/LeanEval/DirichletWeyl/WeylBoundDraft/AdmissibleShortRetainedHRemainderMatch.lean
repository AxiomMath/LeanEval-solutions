module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierBroadCompactSpectrumErrors

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRetainedHRemainderMatch
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open scoped ContDiff

/-- The actual physical core radius; the Gaussian center remains the original one. -/
def radius (q : ℕ)(T : ℝ)(v : DyadicTailSummation.Index)(k : Index 4) : ℝ :=
  T/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)

/-- Exact match of the original normalized compact remainder with the root's genuine mass producer. -/
lemma carrier_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ b d D : ℝ) :
    AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ b
      (AdmissibleShortRetainedHCore.remainder d D (radius q T v k))=
      CarrierBroadCompactSpectrumErrors.logRemainder χ (AdmissibleShortHFullFamily.cutoffs q T M) k 0 0 0
        AdmissibleShortRetainedHCompact.cutoff d D σ T Δ b
        (Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))
        (Real.log (DyadicRescale.firstScale q v.2))
        (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
        (AdmissibleShortRetainedHProfile.phaseScale q v e k σ)
        (AdmissibleShortHGaussianNormalized.stationary σ v.2 e (PhysicalProfileDyadic.scales k)) := by
  simp only [AdmissibleShortRetainedHCore.carrier,
    CarrierBroadCompactSpectrumErrors.logRemainder,radius,
    Real.exp_log (AdmissibleShortHGaussianNormalized.center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k))]
  rfl

/-- One actual normalized carrier spectrum from the root's producer, with all original parameters. -/
def spectrum {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ b d D : ℝ)(ρ : Fin 4→ℝ)(t : Space 4) : ℂ :=
  CompactLogMellin.transform
    (CarrierBroadCompactSpectrumErrors.logRemainder χ (AdmissibleShortHFullFamily.cutoffs q T M) k 0 0 0
      AdmissibleShortRetainedHCompact.cutoff d D σ T Δ b
      (Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))
      (Real.log (DyadicRescale.firstScale q v.2))
      (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
      (AdmissibleShortRetainedHProfile.phaseScale q v e k σ)
      (AdmissibleShortHGaussianNormalized.stationary σ v.2 e (PhysicalProfileDyadic.scales k))) (verticalLine ρ t)

/-- The physical H remainder's exact spectrum is the sum of the two genuinely estimated carriers. -/
lemma vertical_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(d D : ℝ)(ρ : Fin 4→ℝ) :
    verticalSpectrum (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ
      (AdmissibleShortRetainedHCore.remainder d D (radius q T v k))) ρ=
      MellinSpectrumFourthMass.scaled (PhysicalProfileDyadic.scales k)
        (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)) ρ
        (fun t=>spectrum χ T Δ M v e k σ T d D ρ t+spectrum χ T Δ M v e k σ (-T) d D ρ t) := by
  rw [AdmissibleShortRetainedHSpectrum.vertical_carriers χ hΔ hDT hσ M v e k
    (AdmissibleShortRetainedHCore.smooth_remainder d D _) (AdmissibleShortRetainedHCore.compact_remainder d D _),
    carrier_eq χ T Δ M v e k σ T d D,carrier_eq χ T Δ M v e k σ (-T) d D]
  rfl

/-- The actual original H remainder equals the exact two right-contour functionals bounded downstream. -/
lemma series_eq {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ σ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(d D : ℝ)(ρ : Fin 4→ℝ)(hρ : ∀i,1<ρ i) :
    AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ
      (AdmissibleShortRetainedHCore.remainder d D (radius q T v k))=
      AnisotropicPrincipalProfile.error χ
        (MellinSpectrumFourthMass.scaled (PhysicalProfileDyadic.scales k)
          (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)) ρ
          (fun t=>spectrum χ T Δ M v e k σ T d D ρ t+spectrum χ T Δ M v e k σ (-T) d D ρ t)) ρ+
      AnisotropicProfileError.error χ (AdmissibleShortHProfile.twist q false e)
        (MellinSpectrumFourthMass.scaled (PhysicalProfileDyadic.scales k)
          (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)) ρ
          (fun t=>spectrum χ T Δ M v e k σ T d D ρ t+spectrum χ T Δ M v e k σ (-T) d D ρ t)) ρ := by
  rw [AdmissibleShortRetainedHSpectrum.series_eq_both_errors hq χ hχ hΔ hDT hσ M v e k
    (AdmissibleShortRetainedHCore.smooth_remainder d D _) (AdmissibleShortRetainedHCore.compact_remainder d D _) ρ hρ,
    vertical_eq χ hΔ hDT hσ M v e k d D ρ]

end DirichletWeylBound.AdmissibleShortRetainedHRemainderMatch
