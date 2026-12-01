module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCutoffMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.Rellich.GraphClosure
public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicClosedForm
public import Mathlib.Analysis.Normed.Operator.Extend

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LocalCutoffSeed
open MeasureTheory Complex CompactPoincareSeries CompactEuclideanGreen CompactQuotientEnergyCoordinates
open CompactQuotientGreen
open WeightedCompactPoincare WeightedGradientL2 HyperbolicQuotient WeightedTestForm
open LocalCutoffCalculus AutomorphicClosedForm
open scoped ENNReal Topology ContDiff

/-- Actual globally smooth real cutoff with support compactly contained in the upper half-plane. -/
structure Cutoff where
  η : ℂ → ℝ
  smooth : ContDiff ℝ ∞ η
  compact : HasCompactSupport η
  upper : tsupport η ⊆ CompactPoincareSeries.upper

/-- The cutoff support in the genuine upper-half-plane topology. -/
def Cutoff.chart (c : Cutoff) : Set UpperHalfPlane := UpperHalfPlane.coe ⁻¹' tsupport c.η

theorem Cutoff.coe_chart (c : Cutoff) : UpperHalfPlane.coe '' c.chart = tsupport c.η := by
  rw [Cutoff.chart, Set.image_preimage_eq_iff]
  intro z hz
  exact ⟨⟨z,c.upper hz⟩,rfl⟩

theorem Cutoff.compact_chart (c : Cutoff) : IsCompact c.chart := by
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff, c.coe_chart]
  exact c.compact

/-- A uniform height bound on the genuine compact support chart. -/
theorem Cutoff.exists_height (c : Cutoff) : ∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ c.chart, z.im ≤ b := by
  obtain ⟨b,hb⟩ := (c.compact_chart.image UpperHalfPlane.continuous_im).bddAbove
  refine ⟨max 0 b, le_max_left _ _, fun z hz => ?_⟩
  exact (hb ⟨z,hz,rfl⟩).trans (le_max_right _ _)

variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- A genuine smooth seed produces an actual compactly supported Euclidean C1 function. -/
def core (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) :
    SmoothSeed →ₗ[ℝ] RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.C1c (E := ℂ) where
  toFun φ := ⟨cut c.η ℓ (coord (wseries ρ φ.val)),
    (contDiff_cut c.smooth c.upper ℓ (contDiffOn_wchart ρ φ.property.1 φ.property.2)).of_le (by simp),
    compactSupport_cut c.compact ℓ _⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext z
    change cut c.η ℓ (coord (wseries ρ (φ+ψ).val)) z = _
    rw [wseries_add]
    simp only [Submodule.coe_add, cut, coord, Pi.add_apply, map_add, mul_add]
  map_smul' r φ := by
    apply Subtype.ext
    funext z
    have he : wseries ρ (r • φ).val = r • wseries ρ φ.val := by
      have hs : (r:ℂ) • φ = r • φ := by
        apply Subtype.ext
        funext w
        change (r:ℂ) • φ.val w = r • φ.val w
        exact Complex.coe_smul r (φ.val w)
      rw [← hs, wseries_smul_seed, Complex.coe_smul]
    simp only [Submodule.coe_smul, cut, he, coord, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- Original smooth seeds included in the ORIGINAL closed graph domain. -/
def originalGraph : SmoothSeed →ₗ[ℝ] FormDomain ρ hρ :=
  ((testInclusion ρ hρ).comp (valueLinear ρ hρ).rangeRestrict).restrictScalars ℝ

theorem originalGraph_dense : DenseRange (originalGraph ρ hρ) := by
  intro u
  apply closure_mono (s := Set.range (testInclusion ρ hρ)) _ (tests_dense_graphNorm ρ hρ u)
  rintro v ⟨f,rfl⟩
  obtain ⟨φ,rfl⟩ := (LinearMap.surjective_rangeRestrict (valueLinear ρ hρ)) f
  exact ⟨φ,rfl⟩

@[simp] theorem originalGraph_value (φ : SmoothSeed) :
    inclusion ρ hρ (originalGraph ρ hρ φ) = value ρ hρ φ := rfl

@[simp] theorem originalGraph_gradient (φ : SmoothSeed) :
    closedGradient ρ hρ (originalGraph ρ hρ φ) = gradient ρ hρ φ := by
  exact AutomorphicDirichletForm.domainGradient_ofSeed ρ hρ φ

/-- Exact norm of the original graph, retaining its value and full dxdy gradient. -/
theorem originalGraph_norm (φ : SmoothSeed) :
    ‖originalGraph ρ hρ φ‖^2 = ‖value ρ hρ φ‖^2 + ‖gradient ρ hρ φ‖^2 := by
  rw [graph_norm, originalGraph_value, originalGraph_gradient]

end DirichletWeylBound.LocalCutoffSeed
