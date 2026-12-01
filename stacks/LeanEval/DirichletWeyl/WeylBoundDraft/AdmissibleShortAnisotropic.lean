module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicProfileError

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortAnisotropic
open Real Complex MeasureTheory ProductMellin HOctantPoisson AnisotropicHMellin

abbrev Family := DyadicTailSummation.Index → Signs → Amplitude

/-- Every retained dyadic/octant profile has its actual spectral remainder. -/
def amplitudeError {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T : ℝ)
    (R : DyadicTailSummation.Index → Signs → Space → ℂ) (σ : Fin 4 → ℝ) : ℂ :=
  ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    AnisotropicProfileError.error χ (AdmissibleShortHProfile.twist q b e) (R v e) σ

/-- No principal stratum, zero coordinate, or actual transform error has been discarded. -/
def residual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ : ℝ) (M : ℕ) (c : ℝ)
    (R : DyadicTailSummation.Index → Signs → Space → ℂ) (σ : Fin 4 → ℝ) : ℂ :=
  AdmissibleShortHFullMellin.residual χ b T Δ M c+amplitudeError χ b T R σ

/-- The true finiteNEW Poisson/H profile family has an exact anisotropic decomposition.
Only the actual spectrum representation is supplied by the transform producer. -/
theorem finite_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (b : Bool) (T : ℝ) {Δ : ℝ} (hΔ : 0<Δ) (M : ℕ) (hQ : 0≤(q:ℝ)*T)
    {c : ℝ} (hc : 0<c) (hc1 : c<1/2) (σ : Fin 4 → ℝ) (hσ : ∀i,1/2<σ i)
    (L : DyadicTailSummation.Index → Signs → Fin 4 → ℝ) (F : Family)
    (V U : DyadicTailSummation.Index → Signs → ℝ)
    (R : DyadicTailSummation.Index → Signs → Space → ℂ)
    (hrep : ∀v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∀e t,
      verticalSpectrum (AdmissibleShortHFullFamily.profile χ b T Δ M v e) σ t=
        AnisotropicShear.spectrum (kernel q (L v e) (F v e) σ) (V v e) (U v e) t+R v e t)
    (hi : ∀v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∀e,
      Integrable (fun p : Space×ℝ => kernel q (L v e) (F v e) σ p.1 p.2*
        SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (shift σ p.1 p.2))
        (AnisotropicHExchange.measure (U v e))) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=residual χ b T Δ M c R σ+
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
        AnisotropicDualIntegral.dual χ (AdmissibleShortHProfile.twist q b e) (L v e) (F v e) σ (V v e) (U v e) := by
  classical
  rw [AdmissibleShortHFullMellin.finite_eq hq χ hχ b T hΔ M hQ hc hc1 σ hσ]
  unfold AdmissibleShortHFullMellin.nonprincipal
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  have he (v) (hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T)) (e : Signs) :=
    AnisotropicProfileError.profile_eq_dual_add_error χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortHFullFamily.profile χ b T Δ M v e) (R v e) (L v e) (F v e) σ (V v e) (U v e)
      (hrep v hv e) (AdmissibleShortHFullMellin.integrable_nonprincipal hq χ hχ b T hΔ M v e σ hσ) (hi v hv e)
  rw [Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl (fun e _ => he v hv e))]
  simp only [Finset.sum_add_distrib,residual,amplitudeError]
  ring

end DirichletWeylBound.AdmissibleShortAnisotropic
