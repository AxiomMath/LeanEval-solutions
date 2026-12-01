module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPhysicalCoreFUpperTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierFixedCoreFEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreF

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierRetainedCoreFUpperTail
open AdmissibleShortTransverseGeometry AdmissibleShortHGaussianNormalized

/-- The genuine original selected core has arbitrary large-y decay, uniformly in all
packet indices, both carrier signs and the actual broad cutoff. -/
theorem exists_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D) :
    ∃τ : ℝ,0<τ ∧ ∀ (ρ : Fin 4 → ℝ) (N A : ℕ),∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ (T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) → ∀t : Space,∀y : ℝ,
    τ*(T^2/center q v.2 (PhysicalProfileDyadic.scales k))≤|y| →
    (1+‖t‖)^N*‖CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D
      (ProductMellin.verticalLine ρ t) y‖≤
      C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^N*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)*
        (T/center q v.2 (PhysicalProfileDyadic.scales k))*
        (1+2*Real.pi*(T^2/center q v.2 (PhysicalProfileDyadic.scales k))+|y|)^(-(A:ℝ)) := by
  obtain ⟨a₀,a₁,ha,hηs⟩ := CarrierFixedCoreFEnvelope.log_support hd (hd.trans_le hdD)
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos
  refine ⟨4*Real.pi*Real.exp a₁,by positivity,?_⟩
  intro ρ N A
  obtain ⟨C,hC,hb⟩ := CarrierPhysicalCoreFUpperTail.exists_bound BroadUniformLogProfile.family
    (ResidualScalarCutoff.contDiff d (2*D) AdmissibleShortRetainedHGeometry.lower AdmissibleShortRetainedHGeometry.upper)
    ha hηs AdmissibleShortRetainedHCompact.smooth hd hdD AdmissibleShortRetainedHCompact.support
    ρ AdmissibleShortRetainedHCompact.compact_parameterSet N A 0 0 0
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU t y hy
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  obtain ⟨hTp,hR,hUp,hpar⟩ := CarrierSelectedCoreF.parameters hT hk hθ hU (AdmissibleShortHFullFamily.cutoffs q T M)
  simpa only [CarrierSelectedCoreF.value,Real.exp_log hX] using hb
    (AdmissibleShortHFullFamily.cutoffs q T M,k) χ
    (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k))
    σ T Δ b (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)))
    (Real.log (DyadicRescale.firstScale q v.2))
    (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
    (AdmissibleShortHGaussianNormalized.stationary σ v.2 e (PhysicalProfileDyadic.scales k))
    hTp hΔ hDT hσ hbt hUp hpar t y (by simpa only [Real.exp_log hX] using hy)

end DirichletWeylBound.CarrierRetainedCoreFUpperTail
