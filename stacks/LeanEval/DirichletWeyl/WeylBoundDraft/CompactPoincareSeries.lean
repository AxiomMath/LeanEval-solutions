module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPoincareGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.LocallyFiniteDerivatives
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactPoincareSeries
open HyperbolicQuotient CompactPoincareGeometry Filter
open scoped Topology MatrixGroups

def upper : Set ℂ := {z | 0 < z.im}

/-- A compact seed in H, expressed by its smooth zero extension to the complex plane. -/
def SeedSupport (φ : ℂ → ℂ) : Prop := HasCompactSupport φ ∧ tsupport φ ⊆ upper

def term (q : ℕ) (φ : ℂ → ℂ) (g : effectiveGamma0 q) (z : UpperHalfPlane) : ℂ :=
  φ (g • z : UpperHalfPlane)

/-- The genuine full-group Poincaré sum over the effective congruence subgroup. -/
def series (q : ℕ) (φ : ℂ → ℂ) (z : UpperHalfPlane) : ℂ := ∑' g, term q φ g z

def chart (q : ℕ) (φ : ℂ → ℂ) (w : ℂ) : ℂ := series q φ (UpperHalfPlane.ofComplex w)

theorem compact_target {φ : ℂ → ℂ} (hs : SeedSupport φ) :
    IsCompact (UpperHalfPlane.coe ⁻¹' tsupport φ) := by
  apply UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_preimage' hs.1
  simpa [upper, UpperHalfPlane.range_coe, UpperHalfPlane.upperHalfPlaneSet] using hs.2

theorem locallyFinite_support (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) :
    LocallyFinite (fun g => Function.support (term q φ g)) := by
  apply (gamma0_locallyFinite (q := q) (compact_target hs)).subset
  intro g z hz
  exact subset_tsupport φ hz

/-- One finite active group set works on a neighborhood of every point. -/
theorem finite_locally (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) (z : UpperHalfPlane) :
    ∃ s : Finset (effectiveGamma0 q), ∀ᶠ w in 𝓝 z, ∀ g ∉ s, term q φ g w = 0 := by
  classical
  obtain ⟨V, hV, hfin⟩ := locallyFinite_support q hs z
  refine ⟨hfin.toFinset, ?_⟩
  filter_upwards [hV] with w hw
  intro g hg
  by_contra hn
  exact hg (hfin.mem_toFinset.mpr ⟨w, hn, hw⟩)

theorem summable_term (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) (z : UpperHalfPlane) :
    Summable (fun g => term q φ g z) := by
  obtain ⟨s, hs⟩ := finite_locally q hs z
  apply summable_of_ne_finset_zero
  exact hs.self_of_nhds

theorem continuous_term (q : ℕ) {φ : ℂ → ℂ} (hφ : Continuous φ)
    (g : effectiveGamma0 q) : Continuous (term q φ g) := by
  obtain ⟨a, rfl⟩ := gamma0Projection_surjective q g
  exact hφ.comp (UpperHalfPlane.continuous_coe.comp
    (continuous_const_smul (a.val : GL (Fin 2) ℝ)))

theorem continuous_series (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : Continuous φ) : Continuous (series q φ) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨s, hs⟩ := finite_locally q hs z
  apply (continuous_finsetSum s (fun g _ => continuous_term q hφ g)).continuousAt.congr_of_eventuallyEq
  filter_upwards [hs] with w hw
  exact tsum_eq_sum hw

/-- The sum is automorphic, with no global compact-support assertion. -/
theorem series_smul (q : ℕ) (φ : ℂ → ℂ) (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    series q φ (g • z) = series q φ z := by
  simp only [series, term, ← mul_smul]
  exact (Equiv.mulRight g).tsum_eq (fun a : effectiveGamma0 q => φ (a • z : UpperHalfPlane))

theorem ofComplex_continuousAt {w : ℂ} (hw : w ∈ upper) :
    ContinuousAt UpperHalfPlane.ofComplex w := by
  apply UpperHalfPlane.ofComplex.continuousAt
  simpa only [UpperHalfPlane.ofComplex, OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, UpperHalfPlane.range_coe, upper, UpperHalfPlane.upperHalfPlaneSet] using hw

theorem chart_finite_locally (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ) {w : ℂ}
    (hw : w ∈ upper) : ∃ s : Finset (effectiveGamma0 q),
    ∀ᶠ v in 𝓝 w, ∀ g ∉ s, term q φ g (UpperHalfPlane.ofComplex v) = 0 := by
  obtain ⟨s, hs⟩ := finite_locally q hs (UpperHalfPlane.ofComplex w)
  exact ⟨s, (ofComplex_continuousAt hw).eventually hs⟩

/-- Each actual group summand is smooth in the standard complex chart. -/
theorem contDiffAt_term (q : ℕ) {φ : ℂ → ℂ} {k : WithTop ℕ∞} (hφ : ContDiff ℝ k φ)
    (g : effectiveGamma0 q) {w : ℂ} (hw : w ∈ upper) :
    ContDiffAt ℝ k (fun v => term q φ g (UpperHalfPlane.ofComplex v)) w := by
  obtain ⟨a, rfl⟩ := gamma0Projection_surjective q g
  have hm : ContDiffAt ℂ k (PoincareSeries.mobius a.val) w := by
    unfold PoincareSeries.mobius
    exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div
      ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
      (PoincareSeries.denominator_ne_zero a.val ⟨w, hw⟩)
  apply (hφ.contDiffAt.comp w (hm.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw] with v hv
  change φ (a.val • UpperHalfPlane.ofComplex v : UpperHalfPlane) = φ (PoincareSeries.mobius a.val v)
  congr 1
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hv]
  simpa [PoincareSeries.mobius] using UpperHalfPlane.coe_specialLinearGroup_apply a.val ⟨v, hv⟩

theorem contDiffOn_chart (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ)
    {k : WithTop ℕ∞} (hφ : ContDiff ℝ k φ) : ContDiffOn ℝ k (chart q φ) upper := by
  intro w hw
  exact (LocallyFiniteDerivatives.contDiffAt_tsum
    (fun g => contDiffAt_term q hφ g hw) (chart_finite_locally q hs hw)).contDiffWithinAt

/-- Actual derivative interchange at every order; the sums are locally finite. -/
theorem iteratedFDeriv_chart (q : ℕ) {φ : ℂ → ℂ} (hs : SeedSupport φ)
    (n : ℕ) (hφ : ContDiff ℝ n φ) {w : ℂ} (hw : w ∈ upper) :
    iteratedFDeriv ℝ n (chart q φ) w =
      ∑' g : effectiveGamma0 q, iteratedFDeriv ℝ n
        (fun v => term q φ g (UpperHalfPlane.ofComplex v)) w :=
  LocallyFiniteDerivatives.iteratedFDeriv_tsum n
    (fun g => contDiffAt_term q hφ g hw) (chart_finite_locally q hs hw)

end DirichletWeylBound.CompactPoincareSeries
