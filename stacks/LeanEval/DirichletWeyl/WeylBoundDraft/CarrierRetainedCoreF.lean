module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSelectedCoreF

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierRetainedCoreF
open AdmissibleShortTransverseGeometry AdmissibleShortHGaussianNormalized

/-- The actual fixed compact-v cutoff discharges all smoothness and support hypotheses. -/
theorem exists_mass
    {d D : ℝ} (hd : 0<d) (hdD : d≤D) (ρ : Fin 4 → ℝ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ (T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    ∀y : ℝ,
    Integrable (fun t : Space => (1+‖ProductMellin.verticalLine ρ t‖)^4*
      ‖CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D (ProductMellin.verticalLine ρ t) y‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*
      ‖CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D (ProductMellin.verticalLine ρ t) y‖)≤
      (C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^9*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T)/
        (1+|y|/(1+2*Real.pi*(T^2/center q v.2 (PhysicalProfileDyadic.scales k))))^4 := by
  exact CarrierSelectedCoreF.exists_mass AdmissibleShortRetainedHCompact.smooth hd hdD
    (by norm_num : (1/4:ℝ)≤1) AdmissibleShortRetainedHCompact.support ρ

/-- The actual fixed compact-v cutoff discharges all smoothness and support hypotheses. -/
theorem exists_joint_mass
    {d D : ℝ} (hd : 0<d) (hdD : d≤D) (ρ : Fin 4 → ℝ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ (T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    let G : Space×ℝ → ℂ := fun w => CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D (ProductMellin.verticalLine ρ w.1) w.2
    Continuous G ∧ Integrable G ∧
    Integrable (fun w : Space×ℝ => (1+‖ProductMellin.verticalLine ρ w.1‖)^4*‖G w‖) ∧
    (∫w : Space×ℝ,(1+‖ProductMellin.verticalLine ρ w.1‖)^4*‖G w‖)≤
      C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^9*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)*
        (T^2/center q v.2 (PhysicalProfileDyadic.scales k))/T := by
  exact CarrierSelectedCoreF.exists_joint_mass AdmissibleShortRetainedHCompact.smooth hd hdD
    (by norm_num : (1/4:ℝ)≤1) AdmissibleShortRetainedHCompact.support ρ

end DirichletWeylBound.CarrierRetainedCoreF
