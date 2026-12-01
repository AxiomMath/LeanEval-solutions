module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourCoarseMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPrincipalContourRemainder

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierPrincipalCoarseRemainder
open ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- Genuine radius-one contour remainder, retaining its full polynomial scalar loss.
This supplies the bounded-U branch without invoking a nonexistent scalar gap. -/
theorem exists_bound (c : ℝ) (hc : 0<c) (hc2 : c<1/2) {d D : ℝ} (hd : 0<d) (hdD : d≤D) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ} [NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    ∀B : ℝ,0≤B →
    let L := PhysicalProfileDyadic.scales k
    let X := center q v.2 L
    let U := T^2/X
    ‖CarrierPrincipalContourRemainder.term χ T Δ M v e k σ b d D c 1 B‖≤
      C*(q:ℝ)^(c+1)*CompactMellinScaleEnvelope.scale L (1-c) (1+c)*
        ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*Δ^14*X^(-3/2:ℝ)/T*(1+B*U)^9 := by
  obtain ⟨Ce,hCe,he⟩ := CarrierPrincipalContourEnvelope.exists_bound c hc.le hd hdD 0
  obtain ⟨Cm,hCm,hm⟩ := PrincipalContourCoarseMass.exists_bound c hc
  obtain ⟨Cp,hCp,hp⟩ := AnisotropicPrincipalErrorData.exists_bound c 1 hc hc2 (by norm_num)
  refine ⟨Cp*Cm*Ce,by positivity,?_⟩
  intro q iq hq χ hχ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU B hB
  dsimp only
  obtain ⟨hF,hhol,hb⟩ := he χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  have hXp := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hTp := CarrierCoreFCapScale.selected_height_positive hT
  have hY : 0≤B*(T^2/center q v.2 (PhysicalProfileDyadic.scales k)) := by positivity
  have hE : 0≤Ce*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
      Δ^14*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T := by positivity
  have hdta := PrincipalContourData.data hq χ hχ _ (PhysicalProfileDyadic.scales_pos k) _ c 1 _ _ 0 hc hc2
    (by norm_num) hE hY hF hhol hb
  have hmass := hm _ (PhysicalProfileDyadic.scales_pos k) _ _ _ hE hY hF hb
  have herr := hp q hq χ hχ _ _ 1 1 _ _ _ hdta
  simp only [div_one] at herr
  exact herr.trans ((mul_le_mul_of_nonneg_left hmass (by positivity : 0≤Cp*(q:ℝ)^(c+1))).trans_eq (by
    simp only [div_eq_mul_inv]
    ac_rfl))

end DirichletWeylBound.CarrierPrincipalCoarseRemainder
