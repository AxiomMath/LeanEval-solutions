module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPrincipalContourMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierPrincipalContourRemainder
open ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- The literal finite-contour remainder of the actual phase-adapted selected core. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (σ b d D c R B : ℝ) : ℂ :=
  AnisotropicPrincipalShift.remainder χ (PhysicalProfileDyadic.scales k)
    (CarrierPrincipalContourEnvelope.amplitude χ T Δ M v e k σ b d D)
    (1-c) (1+c) R 1 (B*(T^2/center q v.2 (PhysicalProfileDyadic.scales k)))

/-- Genuine finite-contour remainder bound before any radius, width, or selected-family
normalization choice. The principal conductor factor and every raw loss remain explicit. -/
theorem exists_bound (c ε : ℝ) (hc : 0<c) (hc2 : c<1/2) (hε : 0<ε)
    {d D : ℝ} (hd : 0<d) (hdD : d≤D) (N A : ℕ) : ∃τ : ℝ,0<τ ∧ ∃C : ℝ,0<C ∧
    ∀{q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    ∀R B : ℝ,1≤R → 0≤B → 2*R≤τ*(T^2/center q v.2 (PhysicalProfileDyadic.scales k)) →
    let L := PhysicalProfileDyadic.scales k
    let X := center q v.2 L
    let U := T^2/X
    ‖term χ T Δ M v e k σ b d D c R B‖≤
      C*(q:ℝ)^(c+ε)*CompactMellinScaleEnvelope.scale L (1-c) (1+c)*
        ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*X^(-3/2:ℝ)/T*
        (Δ^(14+N)*(B*U)*(1+B*U)^8/R^N+Δ^13*U^(-(A:ℝ))) := by
  obtain ⟨τ,hτ,Ce,hCe,Cm,hCm,hm⟩ := CarrierPrincipalContourMass.exists_bound c hc hc2 hd hdD N A
  obtain ⟨Cp,hCp,hp⟩ := AnisotropicPrincipalErrorData.exists_bound c ε hc hc2 hε
  refine ⟨τ,hτ,Cp*Cm,by positivity,?_⟩
  intro q iq hq χ hχ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU R B hR hB hsmall
  dsimp only
  obtain ⟨hdata,hmass⟩ := hm hq χ hχ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU R B hR hB hsmall
  have herr := hp q hq χ hχ _ _ R 1 _ _ _ hdata
  simp only [div_one] at herr
  exact herr.trans ((mul_le_mul_of_nonneg_left hmass (by positivity : 0≤Cp*(q:ℝ)^(c+ε))).trans_eq (by ring))

end DirichletWeylBound.CarrierPrincipalContourRemainder
