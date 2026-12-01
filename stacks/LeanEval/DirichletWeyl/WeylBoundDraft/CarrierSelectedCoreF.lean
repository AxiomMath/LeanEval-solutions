module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCappedBroadCoreF
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierSelectedCoreF
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierCoreScalarCutoff
open AdmissibleShortTransverseTransform AdmissibleShortHGaussianNormalized

/-- The literal selected positive-phase F, with the exact original H amplitude and
both physical carrier signs admitted through b. -/
def value {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (σ b : ℝ) (ψ : ℝ → ℂ) (d D : ℝ) (ξ : Fin 4 → ℂ) (y : ℝ) : ℂ :=
  let X := center q v.2 (PhysicalProfileDyadic.scales k)
  transform χ 0 0 0
    (BroadUniformLogProfile.family.value (AdmissibleShortHFullFamily.cutoffs q T M,k))
    (physical ψ d D (T/X))
    (ResidualScalarCutoff.cutoff d (2*D) AdmissibleShortRetainedHGeometry.lower AdmissibleShortRetainedHGeometry.upper)
    (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k))
    (2*Real.pi*σ*(T^2/X)) ((d*(T/X))^2/Real.cosh 1^2)
    σ (-1) T Δ b (Real.log X) (Real.log (DyadicRescale.firstScale q v.2))
    (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
    (stationary σ v.2 e (PhysicalProfileDyadic.scales k)) ξ y

/-- All analytic geometric hypotheses are consequences of genuine stationary selection.
The true large-U branch is retained separately, with no lower bound X≥T. -/
lemma parameters {q : ℕ} [NeZero q] {K : ℕ} {T σ θ : ℝ}
    {v : DyadicTailSummation.Index} {e : HOctantPoisson.Signs} {k : PhysicalProfileDyadic.Index 4}
    (hT : 64*Real.pi≤T) (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ)
    (hθ : 0≤θ) (hU : ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k))
    (N : Fin 4 → ℕ) :
    let X := center q v.2 (PhysicalProfileDyadic.scales k)
    0<T ∧ T/Real.exp (Real.log X)≤32*Real.pi ∧ 1≤T^2/Real.exp (Real.log X) ∧
    ∀z∈tsupport (BroadUniformLogProfile.family.value (N,k)),
      0≤Real.log X+z 3 ∧ scaled (stationary σ v.2 e (PhysicalProfileDyadic.scales k)) z∈AdmissibleShortRetainedHCompact.parameterSet := by
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  simp only [Real.exp_log hX]
  refine ⟨CarrierCoreFCapScale.selected_height_positive hT,
    CarrierSelectedRadiusBudget.radius_le hX (AdmissibleShortRetainedHGeometry.center_lower hk),
    (Real.one_le_rpow (CarrierCoreFCapScale.selected_conductor_one q hT) hθ).trans hU,?_⟩
  intro z hz
  have h := AdmissibleShortRetainedHGeometry.all_parameters hT hk N hz
  exact ⟨h.1,h.2.2.2⟩

/-- Uniform actual selected-family mass; its exact original amplitude is retained. -/
theorem exists_mass
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {d D δ : ℝ} (hd : 0<d) (hdD : d≤D)
    (hδ : δ≤1) (hψs : Function.support ψ⊆Icc (-δ) δ) (ρ : Fin 4 → ℝ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ (T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    ∀y : ℝ,
    Integrable (fun t : Space => (1+‖ProductMellin.verticalLine ρ t‖)^4*
      ‖value χ T Δ M v e k σ b ψ d D (ProductMellin.verticalLine ρ t) y‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*
      ‖value χ T Δ M v e k σ b ψ d D (ProductMellin.verticalLine ρ t) y‖)≤
      (C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^9*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T)/
        (1+|y|/(1+2*Real.pi*(T^2/center q v.2 (PhysicalProfileDyadic.scales k))))^4 := by
  obtain ⟨C,hC,hb⟩ := CarrierCappedCoreFMass.exists_bound BroadUniformLogProfile.family
    (by positivity : (0:ℝ)<32*Real.pi) hψ hd hdD
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos
    hδ hψs ρ AdmissibleShortRetainedHCompact.compact_parameterSet 0 0 0
  refine ⟨C,hC,?_⟩
  intro q hq χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  obtain ⟨hTp,hR,hUp,hpar⟩ := parameters hT hk hθ hU (AdmissibleShortHFullFamily.cutoffs q T M)
  simpa only [value,Real.exp_log hX] using hb (AdmissibleShortHFullFamily.cutoffs q T M,k) χ
    (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k))
    σ T Δ b (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)))
    (Real.log (DyadicRescale.firstScale q v.2))
    (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
    (stationary σ v.2 e (PhysicalProfileDyadic.scales k)) hTp hΔ hDT hσ hbt hR hUp hpar

/-- Uniform actual selected-family joint mass; its exact original amplitude is retained. -/
theorem exists_joint_mass
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {d D δ : ℝ} (hd : 0<d) (hdD : d≤D)
    (hδ : δ≤1) (hψs : Function.support ψ⊆Icc (-δ) δ) (ρ : Fin 4 → ℝ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀ (T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    let G : Space×ℝ → ℂ := fun w => value χ T Δ M v e k σ b ψ d D (ProductMellin.verticalLine ρ w.1) w.2
    Continuous G ∧ Integrable G ∧
    Integrable (fun w : Space×ℝ => (1+‖ProductMellin.verticalLine ρ w.1‖)^4*‖G w‖) ∧
    (∫w : Space×ℝ,(1+‖ProductMellin.verticalLine ρ w.1‖)^4*‖G w‖)≤
      C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        Δ^9*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)*
        (T^2/center q v.2 (PhysicalProfileDyadic.scales k))/T := by
  obtain ⟨C,hC,hb⟩ := CarrierCappedCoreFJointMass.exists_bound BroadUniformLogProfile.family
    (by positivity : (0:ℝ)<32*Real.pi) hψ hd hdD
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos
    hδ hψs ρ AdmissibleShortRetainedHCompact.compact_parameterSet 0 0 0
  refine ⟨C,hC,?_⟩
  intro q hq χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  obtain ⟨hTp,hR,hUp,hpar⟩ := parameters hT hk hθ hU (AdmissibleShortHFullFamily.cutoffs q T M)
  simpa only [value,Real.exp_log hX] using hb (AdmissibleShortHFullFamily.cutoffs q T M,k) χ
    (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k))
    σ T Δ b (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)))
    (Real.log (DyadicRescale.firstScale q v.2))
    (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
    (stationary σ v.2 e (PhysicalProfileDyadic.scales k)) hTp hΔ hDT hσ hbt hR hUp hpar

end DirichletWeylBound.CarrierSelectedCoreF
