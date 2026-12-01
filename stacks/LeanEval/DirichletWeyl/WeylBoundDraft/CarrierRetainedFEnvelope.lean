module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreF
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicRadialEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierRetainedFEnvelope
open AdmissibleShortTransverseGeometry AdmissibleShortHGaussianNormalized

/-- The actual retained F is jointly continuous and has a uniform ninth-order transverse
envelope with the genuine scalar-frequency tail and original physical amplitude. -/
theorem exists_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D) (ρ : Fin 4 → ℝ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ (T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    Continuous (fun p : Space×ℝ=>CarrierSelectedCoreF.value χ T Δ M v e k σ b
      AdmissibleShortRetainedHCompact.cutoff d D (ProductMellin.verticalLine ρ p.1) p.2) ∧
    ∀t : Space,∀y : ℝ,(1+‖t‖)^9*
      ‖CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D
        (ProductMellin.verticalLine ρ t) y‖≤
      (C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^9*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T)/
        (1+|y|/(1+2*Real.pi*(T^2/center q v.2 (PhysicalProfileDyadic.scales k))))^4 := by
  obtain ⟨C,hC,hb⟩ := CarrierCappedFixedCoreFEnvelope.exists_bound BroadUniformLogProfile.family
    (by positivity : (0:ℝ)<32*Real.pi) AdmissibleShortRetainedHCompact.smooth hd hdD
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos
    (by norm_num : (1/4:ℝ)≤1) AdmissibleShortRetainedHCompact.support ρ
    AdmissibleShortRetainedHCompact.compact_parameterSet 9 0 0 0
  obtain ⟨_,_,hj⟩ := CarrierRetainedCoreF.exists_joint_mass hd hdD ρ
  refine ⟨C,hC,?_⟩
  intro q hq χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  obtain ⟨hTp,hR,hUp,hpar⟩ := CarrierSelectedCoreF.parameters hT hk hθ hU (AdmissibleShortHFullFamily.cutoffs q T M)
  refine ⟨(hj χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU).1,?_⟩
  simpa only [CarrierSelectedCoreF.value,Real.exp_log hX] using hb (AdmissibleShortHFullFamily.cutoffs q T M,k) χ
    (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k))
    σ T Δ b (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)))
    (Real.log (DyadicRescale.firstScale q v.2))
    (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
    (stationary σ v.2 e (PhysicalProfileDyadic.scales k)) hTp hΔ hDT hσ hbt hR hUp hpar

end DirichletWeylBound.CarrierRetainedFEnvelope
