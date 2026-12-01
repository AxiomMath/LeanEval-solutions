module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullLogGaussianParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullLogGaussianPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortGlobalCompactification
open AdmissibleShortFullLogGaussianParameters

/-- The full moving configuration ranges over this fixed compact contraction of A. -/
def contracted (A : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  (fun p : ℝ × (Fin 3 → ℝ) => p.1 • p.2) '' (Icc (0:ℝ) 1 ×ˢ A)

lemma compact_contracted {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) : IsCompact (contracted A) :=
  (isCompact_Icc.prod hA).image (continuous_fst.smul continuous_snd)

lemma moving_mem {A : Set (Fin 3 → ℝ)} {a : Fin 3 → ℝ} (ha : a∈A) (v : ℝ) :
    AdmissibleShortResidualPhase.moving a v∈contracted A := by
  refine ⟨((Real.cosh v)⁻¹,a),⟨⟨by positivity,?_⟩,ha⟩,?_⟩
  · exact inv_le_one_of_one_le₀ (Real.one_le_cosh v)
  · funext i
    simp [AdmissibleShortResidualPhase.moving,div_eq_mul_inv,mul_comm]

lemma moving_zero (a : Fin 3 → ℝ) : AdmissibleShortResidualPhase.moving a 0=a := by
  funext i
  simp [AdmissibleShortResidualPhase.moving]

/-- Exact all-v amplitude compactification: keep w and both AFE scales, and move v into a/cosh v. -/
lemma amplitude_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b v w r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (z : TriplePhaseGeometry.Vector) :
    AdmissibleShortFullLogGaussianAmplitude.amplitude χ j l m s T Δ b
      (parameters v a w r₁ r₂,z)=
    AdmissibleShortFullLogGaussianAmplitude.amplitude χ j l m s T Δ b
      (parameters 0 (AdmissibleShortResidualPhase.moving a v) w r₁ r₂,z) := by
  unfold AdmissibleShortFullLogGaussianAmplitude.amplitude
  rw [coordinates_parameters,coordinates_parameters]
  simp only [AdmissibleShortFullLogPacket.packetJet,AdmissibleShortFullLogGeometry.multiplier,
    AdmissibleShortFullLogGeometry.geometry,AdmissibleShortIndependentGeometry.multiplier,
    AdmissibleShortIndependentGeometry.base,AdmissibleShortIndependentGeometry.inverse,
    AdmissibleShortIndependentGeometry.movingConfig,moving_zero]

/-- The same identity holds for the genuine spatial Gaussian integral. -/
lemma packet_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b u v w r₁ r₂ : ℝ) (a : Fin 3 → ℝ) :
    AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b u (parameters v a w r₁ r₂)=
    AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b u
      (parameters 0 (AdmissibleShortResidualPhase.moving a v) w r₁ r₂) := by
  unfold AdmissibleShortFullLogGaussianBound.packet TriplePhaseParameterJets.family
  apply integral_congr_ae
  filter_upwards [] with z
  rw [amplitude_eq]

/-- Genuine global-v value bound, derived through the exact compactification. This does not
assert global v-derivative bounds. The independent spectral coordinate w retains arbitrary decay. -/
theorem exists_value_bound {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),∀σ s T Δ b u v w r₁ r₂ : ℝ,
    ∀a∈A,σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0≤u →
    ‖AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b u
      (parameters v a w r₁ r₂)‖≤C*(Real.exp u)^(-3/2:ℝ)/(1+|w|)^M := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortFullLogGaussianParameters.exists_bound 0 0
    (compact_contracted hA) M 0 0 j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b u v w r₁ r₂ a ha hσ hs hΔ hDT hbt hu
  rw [packet_eq]
  have hh := hb χ σ s T Δ b 0 w r₁ r₂ (AdmissibleShortResidualPhase.moving a v)
    hσ hs hΔ hDT hbt (by simp) (moving_mem ha v) (Real.exp u) (Real.one_le_exp_iff.mpr hu)
  simpa only [norm_iteratedFDeriv_zero,Real.log_exp] using hh

end DirichletWeylBound.AdmissibleShortGlobalCompactification
