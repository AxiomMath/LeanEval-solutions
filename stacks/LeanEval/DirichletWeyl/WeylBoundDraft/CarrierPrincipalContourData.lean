module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPrincipalContourEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierPrincipalContourData
open ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- Genuine principal-error Data for the original selected core, with all fields
constructed from the actual amplitude and with V=1. -/
theorem exists_data (c : ℝ) (hc : 0<c) (hc2 : c<1/2) {d D : ℝ} (hd : 0<d) (hdD : d≤D) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ} [NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    ∀R Y : ℝ,1≤R → 0≤Y →
    let L := PhysicalProfileDyadic.scales k
    let F := CarrierPrincipalContourEnvelope.amplitude χ T Δ M v e k σ b d D
    let E := C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*
      Δ^(14+N)*(center q v.2 L)^(-3/2:ℝ)/T
    AnisotropicPrincipalErrorData.Data χ L F c R 1 Y
      (PrincipalContourRadial.horizontal L c R E N) (PrincipalContourRadial.horizontal L c R E N) ∧
    (∫y in Icc (-Y) Y,AnisotropicPrincipalErrorIntegral.mass L F c R
      (PrincipalContourRadial.horizontal L c R E N) (PrincipalContourRadial.horizontal L c R E N) y)≤
        8*Y*PrincipalContourEdges.coefficient L c R E N Y*PrincipalContourRadial.threeMass+
          (∫y in Icc (-(2*R)) (2*R),PrincipalContourMass.smallSlice L F c y)/c^4 := by
  obtain ⟨C,hC,hb⟩ := CarrierPrincipalContourEnvelope.exists_bound c hc.le hd hdD N
  refine ⟨C,hC,?_⟩
  intro q iq hq χ hχ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU R Y hR hY
  dsimp only
  obtain ⟨hF,hhol,hb⟩ := hb χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  have hTp := CarrierCoreFCapScale.selected_height_positive hT
  have hXp := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hB : 0≤C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
      Δ^(14+N)*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T := by positivity
  exact ⟨PrincipalContourData.data hq χ hχ _ (PhysicalProfileDyadic.scales_pos k) _ c R _ Y N hc hc2 hR hB hY hF hhol hb,
    (PrincipalContourMass.integral_bound _ (PhysicalProfileDyadic.scales_pos k) _ c R _ Y N hc hR hB hY hF hb).2⟩

end DirichletWeylBound.CarrierPrincipalContourData
