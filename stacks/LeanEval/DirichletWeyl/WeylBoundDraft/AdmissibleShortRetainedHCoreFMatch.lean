module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPhysicalCoreSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSelectedCoreF

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRetainedHCoreFMatch
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized AdmissibleShortRetainedHCore
open scoped ContDiff

/-- Actual stationary selection forces the residual phase scale to be positive. -/
lemma phase_pos {q : ℕ}[NeZero q]{K : ℕ}{T σ : ℝ}{v : DyadicTailSummation.Index}
    {e : Signs}{k : Index 4}(hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) :
    0<AdmissibleShortRetainedHProfile.phaseScale q v e k σ := by
  have hp := (AdmissibleShortRetainedHGeometry.product_bounds
    (AdmissibleShortRetainedHSelection.mem_selected.mp hk).2).1
  exact mul_pos (center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k))
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<(1/16)^3) hp)

/-- Full-y synthesis of the genuine selected F; its original amplitude is already inside F. -/
def synthesis {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ b d D : ℝ)(ξ : Fin 4→ℂ) : ℂ :=
  ∫y : ℝ,ShortMellinSeparation.character
    (AdmissibleShortRetainedHProfile.phaseScale q v e k σ/(T^2/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))) y*
    CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D
      (CubicPhaseMellin.shift ξ (-y)) y

/-- Exact original core-to-F matching. No large-U restriction is needed for the identity. -/
lemma carrier_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ b d D : ℝ}{K : ℕ}
    (hT : 64*Real.pi≤T)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(hd : 0<d)(hdD : d≤D)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ)(ξ : Fin 4→ℂ) :
    AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
      CompactLogMellin.transform (carrier χ T Δ M v e k σ b
        (core d D (T/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))) ξ=
      synthesis χ T Δ M v e k σ b d D ξ := by
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hp : 0<T := lt_of_lt_of_le (by positivity : (0:ℝ)<64*Real.pi) hT
  have hpar : ∀z∈Function.support (BroadUniformLogProfile.family.value (AdmissibleShortHFullFamily.cutoffs q T M,k)),
      AdmissibleShortRetainedHGeometry.lower*Real.exp (Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))≤
        AdmissibleShortRetainedHProfile.phaseScale q v e k σ*CubicPhaseMellin.ratio (expPoint z) ∧
      AdmissibleShortRetainedHProfile.phaseScale q v e k σ*CubicPhaseMellin.ratio (expPoint z)≤
        AdmissibleShortRetainedHGeometry.upper*Real.exp (Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))) := by
    intro z hz
    have h := AdmissibleShortRetainedHGeometry.all_parameters hT hk
      (AdmissibleShortHFullFamily.cutoffs q T M) (subset_tsupport _ hz)
    simpa only [Real.exp_log hX] using And.intro h.2.1 h.2.2.1
  have h := CarrierPhysicalCoreSpectrum.original_amp χ 0 0 0
    (BroadUniformLogProfile.family.smooth (AdmissibleShortHFullFamily.cutoffs q T M,k))
    (BroadUniformLogProfile.family.compact_value (AdmissibleShortHFullFamily.cutoffs q T M,k))
    AdmissibleShortRetainedHCompact.smooth hd hdD (by norm_num : (1/4:ℝ)≤1)
    AdmissibleShortRetainedHCompact.support AdmissibleShortRetainedHGeometry.lower_pos
    AdmissibleShortRetainedHGeometry.upper_pos hp hΔ hDT hb (phase_pos hk) σ
    (Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))
    (Real.log (DyadicRescale.firstScale q v.2))
    (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
    (stationary σ v.2 e (PhysicalProfileDyadic.scales k)) hpar
    (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)) ξ
  rw [show core d D (T/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))=
    CarrierCoreScalarCutoff.physical AdmissibleShortRetainedHCompact.cutoff d D
      (T/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)) from rfl]
  simpa only [carrier,synthesis,CarrierSelectedCoreF.value,Real.exp_log hX] using h

/-- The exact sheared synthesis is absolutely convergent for every complex Mellin parameter. -/
lemma integrable {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ b d D : ℝ}{K : ℕ}
    (hT : 64*Real.pi≤T)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(hd : 0<d)(hdD : d≤D)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ)(ξ : Fin 4→ℂ) :
    Integrable (fun y : ℝ=>ShortMellinSeparation.character
      (AdmissibleShortRetainedHProfile.phaseScale q v e k σ/(T^2/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))) y*
      CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D
        (CubicPhaseMellin.shift ξ (-y)) y) := by
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hp : 0<T := lt_of_lt_of_le (by positivity : (0:ℝ)<64*Real.pi) hT
  have h := CarrierPhysicalCoreSpectrum.integrable_amp χ 0 0 0
    (BroadUniformLogProfile.family.smooth (AdmissibleShortHFullFamily.cutoffs q T M,k))
    (BroadUniformLogProfile.family.compact_value (AdmissibleShortHFullFamily.cutoffs q T M,k))
    AdmissibleShortRetainedHCompact.smooth hd hdD AdmissibleShortRetainedHCompact.support
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos hp hΔ hDT hb (phase_pos hk) σ
    (Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))
    (Real.log (DyadicRescale.firstScale q v.2))
    (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
    (stationary σ v.2 e (PhysicalProfileDyadic.scales k))
    (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)) ξ
  simpa only [CarrierSelectedCoreF.value,Real.exp_log hX] using h

/-- Literal original physical H-core Mellin transform, with both Gaussian signs and dilation. -/
lemma mellin_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ d D : ℝ}{K : ℕ}
    (hT : 64*Real.pi≤T)(hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(hd : 0<d)(hdD : d≤D)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ)(ξ : Fin 4→ℂ) :
    mellin (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ
      (core d D (T/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))) ξ=
      MellinScaling.factor (PhysicalProfileDyadic.scales k) ξ*
        (synthesis χ T Δ M v e k σ T d D ξ+synthesis χ T Δ M v e k σ (-T) d D ξ) := by
  have hp : 0≤T := by linarith
  rw [AdmissibleShortRetainedHSpectrum.mellin_carriers χ hΔ hDT hσ M v e k
    (smooth_core d D _) (compact_core d D _),mul_add,
    carrier_eq χ hT hΔ hDT (by simp [abs_of_nonneg hp]) hd hdD M v e k hk,
    carrier_eq χ hT hΔ hDT (by simp [abs_of_nonneg hp]) hd hdD M v e k hk]

/-- Actual original physical spectrum, ready for principal and nonprincipal H consumers. -/
def spectrum {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : Index 4)(σ d D : ℝ)(ρ : Fin 4→ℝ)(t : Space 4) : ℂ :=
  MellinScaling.factor (PhysicalProfileDyadic.scales k) (verticalLine ρ t)*
    (synthesis χ T Δ M v e k σ T d D (verticalLine ρ t)+
      synthesis χ T Δ M v e k σ (-T) d D (verticalLine ρ t))

lemma vertical_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ d D : ℝ}{K : ℕ}
    (hT : 64*Real.pi≤T)(hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(hd : 0<d)(hdD : d≤D)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ)(ρ : Fin 4→ℝ) :
    verticalSpectrum (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ
      (core d D (T/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))) ρ=
      spectrum χ T Δ M v e k σ d D ρ := by
  funext t
  exact mellin_eq χ hT hΔ hDT hσ hd hdD M v e k hk (verticalLine ρ t)

/-- Actual H-core arithmetic series equals the original error functionals of the true F spectrum. -/
lemma series_eq {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    {T Δ σ d D : ℝ}{K : ℕ}(hT : 64*Real.pi≤T)(hΔ : 1≤Δ)(hDT : Δ≤T)(hσ : σ^2=1)(hd : 0<d)(hdD : d≤D)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ)(τ : Fin 4→ℝ)(hτ : ∀i,1<τ i) :
    AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ
      (core d D (T/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))=
      AnisotropicPrincipalProfile.error χ (spectrum χ T Δ M v e k σ d D τ) τ+
      AnisotropicProfileError.error χ (AdmissibleShortHProfile.twist q false e)
        (spectrum χ T Δ M v e k σ d D τ) τ := by
  rw [AdmissibleShortRetainedHSpectrum.series_eq_both_errors hq χ hχ hΔ hDT hσ M v e k
    (smooth_core d D _) (compact_core d D _) τ hτ,
    vertical_eq χ hT hΔ hDT hσ hd hdD M v e k hk]

end DirichletWeylBound.AdmissibleShortRetainedHCoreFMatch
