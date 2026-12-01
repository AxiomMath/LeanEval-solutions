module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreFUpperMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalSpectrumRestriction
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalRightSpectrum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierRetainedCoreFTailSpectrum
open AdmissibleShortTransverseGeometry AdmissibleShortHGaussianNormalized

/-- The literal original selected F spectrum restricted to actual scalar frequencies S. -/
def spectrum {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (σ b d D : ℝ) (ρ : Fin 4 → ℝ) (S : Set ℝ) : Space → ℂ :=
  PhysicalSpectrumRestriction.spectrum (PhysicalProfileDyadic.scales k)
    (CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D) ρ
    (AdmissibleShortRetainedHProfile.phaseScale q v e k σ/(T^2/center q v.2 (PhysicalProfileDyadic.scales k))) S

/-- Actual physical spectral truncation error has arbitrary inverse-U L1 saving,
including its original Mellin dilation and residual character. -/
theorem exists_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D) :
    ∃τ : ℝ,0<τ ∧ ∀(ρ : Fin 4 → ℝ) (A : ℕ),∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀(T Δ σ b θ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs)(k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    let U := T^2/center q v.2 (PhysicalProfileDyadic.scales k)
    ∀S : Set ℝ,MeasurableSet S → (∀y∈S,τ*U≤|y|) →
    Integrable (spectrum χ T Δ M v e k σ b d D ρ S) ∧
    (∫t : Space,‖spectrum χ T Δ M v e k σ b d D ρ S t‖)≤
      C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^5*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)*
        (T/center q v.2 (PhysicalProfileDyadic.scales k))*(∏i,PhysicalProfileDyadic.scales k i^(ρ i))/U^A := by
  obtain ⟨τ,hτ,hb⟩ := CarrierRetainedCoreFUpperMass.exists_bound hd hdD
  refine ⟨τ,hτ,?_⟩
  intro ρ A
  obtain ⟨C,hC,he⟩ := hb ρ 0 A
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  dsimp only
  intro S hS hout
  have hc := CarrierRetainedCoreFContinuity.joint hd hdD ρ χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  obtain ⟨hi,hbound⟩ := he χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU S hS hout
  simp only [pow_zero,one_mul,zero_add] at hi hbound
  obtain ⟨his,hm⟩ := PhysicalSpectrumRestriction.integrable_mass (PhysicalProfileDyadic.scales k)
    (PhysicalProfileDyadic.scales_pos k) _ ρ
    (AdmissibleShortRetainedHProfile.phaseScale q v e k σ/(T^2/center q v.2 (PhysicalProfileDyadic.scales k))) S hc hi
  refine ⟨his,hm.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hbound
    (Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _))).trans_eq (by ring)

/-- The true principal functional of the omitted spectrum inherits arbitrary U saving;
its conductor and original scale factors remain explicit. -/
theorem exists_principal_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D)
    (c ε : ℝ) (hc : 0<c) (hε : 0<ε) :
    ∃τ : ℝ,0<τ ∧ ∀A : ℕ,∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ b θ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs)(k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    let U := T^2/center q v.2 (PhysicalProfileDyadic.scales k)
    ∀S : Set ℝ,MeasurableSet S → (∀y∈S,τ*U≤|y|) →
    ‖AnisotropicPrincipalProfile.error χ (spectrum χ T Δ M v e k σ b d D (fun _=>1+c) S) (fun _=>1+c)‖≤
      C*(q:ℝ)^ε*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^5*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)*
        (T/center q v.2 (PhysicalProfileDyadic.scales k))*(∏i,PhysicalProfileDyadic.scales k i^(1+c))/U^A := by
  obtain ⟨τ,hτ,hb⟩ := exists_bound hd hdD
  obtain ⟨Cp,hCp,hp⟩ := PrincipalRightSpectrum.exists_bound c ε hc hε
  refine ⟨τ,hτ,?_⟩
  intro A
  obtain ⟨C,hC,he⟩ := hb (fun _=>1+c) A
  refine ⟨Cp*C,mul_pos hCp hC,?_⟩
  intro q iq hq χ hχ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  dsimp only
  intro S hS hout
  obtain ⟨hi,hm⟩ := he χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU S hS hout
  exact (hp q hq χ hχ _ hi.norm).trans
    ((mul_le_mul_of_nonneg_left hm (by positivity : 0≤Cp*(q:ℝ)^ε)).trans_eq (by ring))

end DirichletWeylBound.CarrierRetainedCoreFTailSpectrum
