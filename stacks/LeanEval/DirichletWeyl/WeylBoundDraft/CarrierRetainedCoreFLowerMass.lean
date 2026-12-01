module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreFLowerTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreFContinuity
public import LeanEval.DirichletWeyl.WeylBoundDraft.RapidVerticalPolynomialMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierRetainedCoreFLowerMass
open AdmissibleShortTransverseGeometry AdmissibleShortHGaussianNormalized

/-- Actual arbitrary-degree weighted transverse mass on the small scalar-frequency range.
No principal norm, spectral gap, or density-jet bound is a premise. -/
theorem exists_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D) :
    ∃τ : ℝ,0<τ ∧ ∀ (ρ : Fin 4 → ℝ) (n A : ℕ),∃C : ℝ,0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ (T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) → ∀y : ℝ,
    |y|≤τ*(T^2/center q v.2 (PhysicalProfileDyadic.scales k)) →
    Integrable (fun t : Space => (1+‖ProductMellin.verticalLine ρ t‖)^n*
      ‖CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D
        (ProductMellin.verticalLine ρ t) y‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^n*
      ‖CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D
        (ProductMellin.verticalLine ρ t) y‖)≤
      C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^(n+5)*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)*
        (T/center q v.2 (PhysicalProfileDyadic.scales k))*
        (1+2*Real.pi*(T^2/center q v.2 (PhysicalProfileDyadic.scales k))+|y|)^(-(A:ℝ)) := by
  obtain ⟨τ,hτ,hb⟩ := CarrierRetainedCoreFLowerTail.exists_bound hd hdD
  refine ⟨τ,hτ,?_⟩
  intro ρ n A
  obtain ⟨Ce,hCe,he⟩ := hb ρ (n+5) A
  obtain ⟨Cm,hCm,hm⟩ := RapidVerticalPolynomialMass.exists_bound ρ n
  refine ⟨Cm*Ce,mul_pos hCm hCe,?_⟩
  intro q iq χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU y hy
  have hc := CarrierRetainedCoreFContinuity.joint hd hdD ρ χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  have hcont := hc.comp (show Continuous (fun t : Space => (t,y)) from continuous_id.prodMk continuous_const)
  dsimp only [Function.comp_def] at hcont
  have hTp : 0<T := CarrierCoreFCapScale.selected_height_positive hT
  have hXp := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  obtain ⟨hi,hbound⟩ := hm _ hcont.aestronglyMeasurable
    (Ce*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^(n+5)*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)*
        (T/center q v.2 (PhysicalProfileDyadic.scales k))*
        (1+2*Real.pi*(T^2/center q v.2 (PhysicalProfileDyadic.scales k))+|y|)^(-(A:ℝ)))
    (by positivity) (by
      intro t
      exact he χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU t y hy)
  refine ⟨hi,?_⟩
  exact hbound.trans_eq (by ring)

end DirichletWeylBound.CarrierRetainedCoreFLowerMass
