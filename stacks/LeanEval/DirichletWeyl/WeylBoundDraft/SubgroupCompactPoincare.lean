module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientGreen
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SubgroupCompactPoincare
open HyperbolicQuotient CompactPoincareGeometry CompactPoincareSeries CompactEuclideanGreen
open CompactPoincareLaplacian MobiusLaplacian CompactQuotientGreen Complex MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate

def lift {H : Subgroup EffectiveModular} (g : H) : SL2 :=
  (effectiveProjection_surjective g.val).choose

lemma lift_smul {H : Subgroup EffectiveModular} (g : H) (z : UpperHalfPlane) :
    g • z = lift g • z := by
  change g.val • z = lift g • z
  have h := (effectiveProjection_surjective g.val).choose_spec
  rw [←h,effectiveProjection_smul]
  rfl

def term (H : Subgroup EffectiveModular) (φ : ℂ → ℂ) (g : H) (z : UpperHalfPlane) : ℂ :=
  φ (g • z : UpperHalfPlane)

/-- The genuine full-group Poincaré sum over the effective congruence subgroup. -/
def series (H : Subgroup EffectiveModular) (φ : ℂ → ℂ) (z : UpperHalfPlane) : ℂ := ∑' g, term H φ g z

def chart (H : Subgroup EffectiveModular) (φ : ℂ → ℂ) (w : ℂ) : ℂ := series H φ (UpperHalfPlane.ofComplex w)

theorem locallyFinite_support (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} (hs : SeedSupport φ) :
    LocallyFinite (fun g => Function.support (term H φ g)) := by
  apply (locallyFinite_preimage_compact (G := H) (compact_target hs)).subset
  intro g z hz
  exact subset_tsupport φ hz

/-- One finite active group set works on a neighborhood of every point. -/
theorem finite_locally (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} (hs : SeedSupport φ) (z : UpperHalfPlane) :
    ∃ s : Finset (H), ∀ᶠ w in 𝓝 z, ∀ g ∉ s, term H φ g w = 0 := by
  classical
  obtain ⟨V, hV, hfin⟩ := locallyFinite_support H hs z
  refine ⟨hfin.toFinset, ?_⟩
  filter_upwards [hV] with w hw
  intro g hg
  by_contra hn
  exact hg (hfin.mem_toFinset.mpr ⟨w, hn, hw⟩)

theorem summable_term (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} (hs : SeedSupport φ) (z : UpperHalfPlane) :
    Summable (fun g => term H φ g z) := by
  obtain ⟨s, hs⟩ := finite_locally H hs z
  apply summable_of_ne_finset_zero
  exact hs.self_of_nhds

theorem continuous_term (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} (hφ : Continuous φ)
    (g : H) : Continuous (term H φ g) := by
  change Continuous (fun z : UpperHalfPlane => φ (g • z : UpperHalfPlane))
  simp only [lift_smul]
  exact hφ.comp (UpperHalfPlane.continuous_coe.comp
    (continuous_const_smul (lift g : GL (Fin 2) ℝ)))

theorem continuous_series (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} (hs : SeedSupport φ)
    (hφ : Continuous φ) : Continuous (series H φ) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨s, hs⟩ := finite_locally H hs z
  apply (continuous_finsetSum s (fun g _ => continuous_term H hφ g)).continuousAt.congr_of_eventuallyEq
  filter_upwards [hs] with w hw
  exact tsum_eq_sum hw

/-- The sum is automorphic, with no global compact-support assertion. -/
theorem series_smul (H : Subgroup EffectiveModular) (φ : ℂ → ℂ) (g : H) (z : UpperHalfPlane) :
    series H φ (g • z) = series H φ z := by
  simp only [series, term, ← mul_smul]
  exact (Equiv.mulRight g).tsum_eq (fun a : H => φ (a • z : UpperHalfPlane))

theorem ofComplex_continuousAt {w : ℂ} (hw : w ∈ upper) :
    ContinuousAt UpperHalfPlane.ofComplex w := by
  apply UpperHalfPlane.ofComplex.continuousAt
  simpa only [UpperHalfPlane.ofComplex, OpenPartialHomeomorph.symm_source,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, UpperHalfPlane.range_coe, upper, UpperHalfPlane.upperHalfPlaneSet] using hw

theorem chart_finite_locally (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} (hs : SeedSupport φ) {w : ℂ}
    (hw : w ∈ upper) : ∃ s : Finset (H),
    ∀ᶠ v in 𝓝 w, ∀ g ∉ s, term H φ g (UpperHalfPlane.ofComplex v) = 0 := by
  obtain ⟨s, hs⟩ := finite_locally H hs (UpperHalfPlane.ofComplex w)
  exact ⟨s, (ofComplex_continuousAt hw).eventually hs⟩

/-- Each actual group summand is smooth in the standard complex chart. -/
theorem contDiffAt_term (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} {k : WithTop ℕ∞} (hφ : ContDiff ℝ k φ)
    (g : H) {w : ℂ} (hw : w ∈ upper) :
    ContDiffAt ℝ k (fun v => term H φ g (UpperHalfPlane.ofComplex v)) w := by
  let a := lift g
  have hm : ContDiffAt ℂ k (PoincareSeries.mobius a) w := by
    unfold PoincareSeries.mobius
    exact ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div
      ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
      (PoincareSeries.denominator_ne_zero a ⟨w, hw⟩)
  apply (hφ.contDiffAt.comp w (hm.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw] with v hv
  change φ (g • UpperHalfPlane.ofComplex v : UpperHalfPlane) = φ (PoincareSeries.mobius a v)
  rw [lift_smul,UpperHalfPlane.ofComplex_apply_of_im_pos hv]
  congr 1
  simpa [PoincareSeries.mobius] using UpperHalfPlane.coe_specialLinearGroup_apply a ⟨v,hv⟩

theorem contDiffOn_chart (H : Subgroup EffectiveModular) {φ : ℂ → ℂ} (hs : SeedSupport φ)
    {k : WithTop ℕ∞} (hφ : ContDiff ℝ k φ) : ContDiffOn ℝ k (chart H φ) upper := by
  intro w hw
  exact (LocallyFiniteDerivatives.contDiffAt_tsum
    (fun g => contDiffAt_term H hφ g hw) (chart_finite_locally H hs hw)).contDiffWithinAt

end DirichletWeylBound.SubgroupCompactPoincare
