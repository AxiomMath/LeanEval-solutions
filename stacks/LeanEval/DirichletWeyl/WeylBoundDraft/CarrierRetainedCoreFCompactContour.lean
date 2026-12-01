module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCompactContourEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreF

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierRetainedCoreFCompactContour
open AdmissibleShortTransverseGeometry AdmissibleShortHGaussianNormalized

/-- Uniform transverse envelope for the actual selected core on every fixed compact
set of real contours, with both original carrier signs and true R<=32*pi geometry. -/
theorem exists_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D)
    (J : Set (Fin 4 → ℝ)) (hJ : IsCompact J) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀ρ∈J,
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ (T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) → ∀t : Space,∀y : ℝ,
    (1+‖t‖)^N*‖CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D
      (ProductMellin.verticalLine ρ t) y‖≤
      (C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^N*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T)/
        (1+|y|/(1+2*Real.pi*(T^2/center q v.2 (PhysicalProfileDyadic.scales k))))^4 := by
  obtain ⟨C,hC,hb⟩ := CarrierCompactContourEnvelope.exists_bound BroadUniformLogProfile.family
    (by positivity : (0:ℝ)<32*Real.pi) AdmissibleShortRetainedHCompact.smooth hd hdD
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos
    (by norm_num : (1/4:ℝ)≤1) AdmissibleShortRetainedHCompact.support
    J hJ AdmissibleShortRetainedHCompact.compact_parameterSet N 0 0 0
  refine ⟨C,hC,?_⟩
  intro ρ hρ q iq χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU t y
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  obtain ⟨hTp,hR,hUp,hpar⟩ := CarrierSelectedCoreF.parameters hT hk hθ hU (AdmissibleShortHFullFamily.cutoffs q T M)
  simpa only [CarrierSelectedCoreF.value,Real.exp_log hX] using hb
    (AdmissibleShortHFullFamily.cutoffs q T M,k) ρ hρ χ
    (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k))
    σ T Δ b (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)))
    (Real.log (DyadicRescale.firstScale q v.2))
    (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
    (AdmissibleShortHGaussianNormalized.stationary σ v.2 e (PhysicalProfileDyadic.scales k))
    hTp hΔ hDT hσ hbt hR hUp hpar t y

end DirichletWeylBound.CarrierRetainedCoreFCompactContour
