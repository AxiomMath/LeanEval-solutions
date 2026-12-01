module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalCutoffSeedNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.Rellich.Rellich

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LocalClosedH1
open MeasureTheory Complex CompactPoincareSeries CompactEuclideanGreen CompactQuotientGreen
open WeightedGradientL2
open HyperbolicQuotient AutomorphicClosedForm LocalCutoffSeed
open RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean
open scoped ENNReal Topology ContDiff
variable {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (hρ : ∀ g, ‖ρ g‖ = 1)

/-- Genuine cutoff C1c value-gradient graph on the original test seeds. -/
def seedGraph (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) :
    SmoothSeed →ₗ[ℝ] h1 (μ := (volume : Measure ℂ)) (E := ℂ) :=
  (coreToH1 (E := ℂ) (volume : Measure ℂ)).comp (core ρ c ℓ)

/-- Bounded real-linear localization of the ORIGINAL closed graph domain. -/
def localization (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) :
    FormDomain ρ hρ →L[ℝ] h1 (μ := (volume : Measure ℂ)) (E := ℂ) :=
  (seedGraph ρ c ℓ).extendOfNorm (originalGraph ρ hρ)

/-- The extended map is exactly the genuine cutoff graph on all original tests. -/
theorem localization_test (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) (φ : SmoothSeed) :
    localization ρ hρ c ℓ (originalGraph ρ hρ φ) = coreToH1 (E := ℂ) (volume : Measure ℂ) (core ρ c ℓ φ) :=
  LinearMap.extendOfNorm_eq (originalGraph_dense ρ hρ)
    (LocalCutoffSeedNorm.exists_graph_bound ρ hρ c ℓ) φ

/-- Literal support of a C1c function gives membership in the actual extension-by-zero range. -/
theorem core_support {S : Set ℂ} (hS : MeasurableSet S) (f : C1c (E := ℂ))
    (hf : tsupport f.val ⊆ S) : coreToH1 (E := ℂ) (volume : Measure ℂ) f ∈ h1On S hS := by
  have hm := memLp_of_mem_C1c (μ := (volume : Measure ℂ)) f.property
  have hr := hm.mono_measure (Measure.restrict_le_self (s := S))
  change toL2 (μ := volume) f ∈ LinearMap.range (Lp.extendByZeroₗᵢ (μ := volume) (E := ℝ) (p := 2) hS).toLinearMap
  refine ⟨hr.toLp f.val, ?_⟩
  apply Lp.ext
  filter_upwards [Lp.extendByZeroₗᵢ_ae_eq hS (hr.toLp f.val), hm.coeFn_toLp,
    (ae_restrict_iff' hS).mp hr.coeFn_toLp] with z he hv hs
  change (toL2 (μ := volume) f) z = f.val z at hv
  change ((Lp.extendByZeroₗᵢ (μ := volume) (E := ℝ) (p := 2) hS) (hr.toLp f.val) : ℂ → ℝ) z = _
  rw [he]
  change S.indicator (hr.toLp f.val) z = (toL2 (μ := volume) f) z
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz, hs hz]
    exact hv.symm
  · rw [Set.indicator_of_notMem hz]
    rw [hv]
    symm
    by_contra hne
    exact hz (hf (subset_closure hne))

/-- Fixed-support H1 is a closed subspace of the genuine Euclidean graph closure. -/
theorem isClosed_supported (S : Set ℂ) (hS : MeasurableSet S) :
    IsClosed (h1On S hS : Set (h1 (μ := (volume : Measure ℂ)) (E := ℂ))) :=
  (isClosed_range_extendByZero S hS).preimage (h1ToL2 (μ := (volume : Measure ℂ))).continuous

/-- Fixed support survives passage through the original closed graph. -/
theorem localization_supported (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) (u : FormDomain ρ hρ) :
    localization ρ hρ c ℓ u ∈ h1On (tsupport c.η) (isClosed_tsupport c.η).measurableSet := by
  refine (originalGraph_dense ρ hρ).induction_on
    (p := fun v => localization ρ hρ c ℓ v ∈ h1On (tsupport c.η) (isClosed_tsupport c.η).measurableSet)
    u ((isClosed_supported _ _).preimage (localization ρ hρ c ℓ).continuous) ?_
  intro φ
  rw [localization_test]
  exact core_support _ _ (LocalCutoffCalculus.support_cut _ _ _)

/-- Actual fixed-support Euclidean H1 consumer of the original form domain. -/
def supported (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) :
    FormDomain ρ hρ →L[ℝ] h1On (tsupport c.η) (isClosed_tsupport c.η).measurableSet :=
  (localization ρ hρ c ℓ).codRestrict _ (localization_supported ρ hρ c ℓ)

/-- The local value map is compact by the proved fixed-support Euclidean Rellich theorem. -/
def localValue (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) : FormDomain ρ hρ →L[ℝ] Lp ℝ 2 (volume : Measure ℂ) :=
  (h1OnToL2 _ (isClosed_tsupport c.η).measurableSet).comp (supported ρ hρ c ℓ)

theorem compact_localValue (c : Cutoff) (ℓ : ℂ →L[ℝ] ℝ) : IsCompactOperator (localValue ρ hρ c ℓ) :=
  (isCompactOperator_h1OnToL2 c.compact (isClosed_tsupport c.η).measurableSet).comp_clm _

end DirichletWeylBound.LocalClosedH1
