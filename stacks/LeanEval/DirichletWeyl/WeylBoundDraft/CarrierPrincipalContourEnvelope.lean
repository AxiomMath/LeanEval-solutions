module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreFEntire
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreFCompactContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreFContinuity
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourData

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierPrincipalContourEnvelope
open ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- Literal one-carrier phase-adapted F with the original physical character argument.
V=1 is fixed, with no extra scalar Mellin normalization. -/
def amplitude {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ) (M : ℕ)
    (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (σ b d D : ℝ) : Amplitude :=
  PhysicalPrincipalAmplitude.amplitude q (PhysicalProfileDyadic.scales k)
    (AdmissibleShortRetainedHProfile.phaseScale q v e k σ/(T^2/center q v.2 (PhysicalProfileDyadic.scales k)))
    (CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D)

/-- Uniform actual radial bound on the complete closed rectangle of mixed contours,
with actual joint continuity and actual coordinate holomorphy. -/
theorem exists_bound (c : ℝ) (_hc : 0≤c) {d D : ℝ} (hd : 0<d) (hdD : d≤D) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀{q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    ∀(T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    let F := amplitude χ T Δ M v e k σ b d D
    (∀ρ,Continuous (fun p : Space×ℝ=>F (verticalLine ρ p.1) p.2)) ∧
    (∀s y j,DifferentiableAt ℂ (fun w=>F (Function.update s j w) y) (s j)) ∧
    (∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
      (1+‖t‖)^(14+N)*‖F (verticalLine ρ t) y‖≤
        C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
          Δ^(14+N)*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T) := by
  let J : Set (Fin 4→ℝ) := Icc (fun _=>1-c) (fun _=>1+c)
  obtain ⟨C,hC,hb⟩ := CarrierRetainedCoreFCompactContour.exists_bound hd hdD J isCompact_Icc (14+N)
  refine ⟨C,hC,?_⟩
  intro q iq χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  dsimp only
  have hTp := CarrierCoreFCapScale.selected_height_positive hT
  have hXp := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  refine ⟨?_,?_,?_⟩
  · intro ρ
    exact PhysicalPrincipalAmplitude.continuous q (PhysicalProfileDyadic.scales k) _ _ ρ
      (CarrierRetainedCoreFContinuity.joint hd hdD ρ χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU)
  · intro s y j
    exact PhysicalPrincipalAmplitude.differentiableAt_coordinate q (PhysicalProfileDyadic.scales k) _ _ s y j
      ((CarrierRetainedCoreFEntire.differentiable_update χ hTp hΔ hDT hd M v e k σ b hbt.le s y j) (s j))
  · intro ρ hρ t y
    have hρJ : ρ∈J := ⟨fun i=>(hρ i).1,fun i=>(hρ i).2⟩
    have hh := hb ρ hρJ χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU t y
    unfold amplitude
    rw [PhysicalPrincipalAmplitude.norm_amplitude q _ (PhysicalProfileDyadic.scales_pos k)]
    apply hh.trans
    apply div_le_self (by positivity)
    apply one_le_pow₀
    have h : 0≤|y|/(1+2*Real.pi*(T^2/center q v.2 (PhysicalProfileDyadic.scales k))) := by positivity
    linarith

end DirichletWeylBound.CarrierPrincipalContourEnvelope
