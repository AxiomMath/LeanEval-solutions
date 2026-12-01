module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPrincipalContourRemainder
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalMixedJointIntegrable
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedFLeftPrincipal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierPrincipalContourShift
open ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- Exact right-to-left principal equality for the actual selected carrier, including
its literal finite-contour remainder and original physical scalar normalization. -/
theorem right_eq_left_add {c d D : ℝ} (hc : 0<c) (hc2 : c<1/2) (hd : 0<d) (hdD : d≤D)
    {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (hT : 64*Real.pi≤T) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hσ : σ^2=1) (hbt : |b|=T)
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) (hθ : 0≤θ)
    (hU : ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k))
    (R B : ℝ) (hR : 0≤R) (hB : 0≤B) :
    AnisotropicPrincipal.principal χ (PhysicalProfileDyadic.scales k)
      (CarrierPrincipalContourEnvelope.amplitude χ T Δ M v e k σ b d D) (fun _=>1+c) 1
      (B*(T^2/center q v.2 (PhysicalProfileDyadic.scales k)))=
        CarrierRetainedFLeftPrincipal.term χ T Δ M v e k σ b d D c B+
          CarrierPrincipalContourRemainder.term χ T Δ M v e k σ b d D c R B := by
  obtain ⟨C,hC,hb⟩ := CarrierPrincipalContourEnvelope.exists_bound c hc.le hd hdD 0
  obtain ⟨hF,hhol,hrad⟩ := hb χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  have hXp := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hTp := CarrierCoreFCapScale.selected_height_positive hT
  have hE : 0≤C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
      Δ^(14+0)*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T := by positivity
  have hi (n : ℕ) (_hn : n≤4) := PrincipalMixedJointIntegrable.integrable hq χ hχ hc hc2
    (PhysicalProfileDyadic.scales k) (PhysicalProfileDyadic.scales_pos k)
    (CarrierPrincipalContourEnvelope.amplitude χ T Δ M v e k σ b d D)
    (AnisotropicPrincipalProduct.line (1-c) (1+c) n) (AnisotropicPrincipalErrorIntegral.line_mixed c n)
    (hF _) _ (B*(T^2/center q v.2 (PhysicalProfileDyadic.scales k))) hE (by positivity)
    (fun t y=>PrincipalWeightRegularity.lower_radial (by norm_num : 13≤14+0)
      (fun t=>hrad _ (PrincipalContourRadial.mixed_mem hc.le n) t y) t)
  exact (AnisotropicPrincipalShift.principal_eq_shift_add_remainder hq χ hχ _ _
    (by linarith) (by linarith) hR 1 _ (fun y _ _ s _ j=>hhol s y j) hi).2

end DirichletWeylBound.CarrierPrincipalContourShift
