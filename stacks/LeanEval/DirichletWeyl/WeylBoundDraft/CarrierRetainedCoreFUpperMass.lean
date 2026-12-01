module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreFUpperTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreFContinuity
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalUpperTailMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierRetainedCoreFUpperMass
open AdmissibleShortTransverseGeometry AdmissibleShortHGaussianNormalized

/-- Actual full joint upper-y mass, including arbitrary polynomial shear weight.
This gives a quantitative truncation error; no compact spectral support is assumed. -/
theorem exists_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D) :
    ∃τ : ℝ,0<τ ∧ ∀(ρ : Fin 4 → ℝ) (n A : ℕ),∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀(T Δ σ b θ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs)(k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    let U := T^2/center q v.2 (PhysicalProfileDyadic.scales k)
    let F : Space×ℝ → ℂ := fun p => CarrierSelectedCoreF.value χ T Δ M v e k σ b
      AdmissibleShortRetainedHCompact.cutoff d D (ProductMellin.verticalLine ρ p.1) p.2
    ∀S : Set ℝ,MeasurableSet S → (∀y∈S,τ*U≤|y|) →
    Integrable (fun p : Space×ℝ => (1+‖ProductMellin.verticalLine ρ p.1‖+|p.2|)^n*‖F p‖)
      (volume.prod (volume.restrict S)) ∧
    (∫p : Space×ℝ,(1+‖ProductMellin.verticalLine ρ p.1‖+|p.2|)^n*‖F p‖
      ∂volume.prod (volume.restrict S))≤
      C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^(n+5)*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)*
        (T/center q v.2 (PhysicalProfileDyadic.scales k))/U^A := by
  obtain ⟨τ,hτ,hb⟩ := CarrierRetainedCoreFUpperTail.exists_bound hd hdD
  refine ⟨τ,hτ,?_⟩
  intro ρ n A
  obtain ⟨Ce,hCe,he⟩ := hb ρ (n+5) (n+A+2)
  obtain ⟨Cm,hCm,hm⟩ := VerticalUpperTailMass.exists_bound ρ n A
  refine ⟨Cm*Ce,mul_pos hCm hCe,?_⟩
  intro q iq χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  dsimp only
  intro S hS hout
  have hTp := CarrierCoreFCapScale.selected_height_positive hT
  have hXp := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hc := CarrierRetainedCoreFContinuity.joint hd hdD ρ χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  obtain ⟨hi,hbound⟩ := hm _ hc
    (Ce*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
      Δ^(n+5)*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)*
      (T/center q v.2 (PhysicalProfileDyadic.scales k)))
    (T^2/center q v.2 (PhysicalProfileDyadic.scales k)) (2*Real.pi)
    (by positivity) (by positivity) (by nlinarith [Real.pi_gt_three]) S hS (by
      intro t y hy
      exact he χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU t y (hout y hy))
  exact ⟨hi,hbound.trans_eq (by ring)⟩

end DirichletWeylBound.CarrierRetainedCoreFUpperMass
