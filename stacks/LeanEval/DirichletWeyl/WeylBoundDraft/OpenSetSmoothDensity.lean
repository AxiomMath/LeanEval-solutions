module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.OpenSetSmoothDensity
open MeasureTheory ENNReal Function
open scoped Topology ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_approx_support (μ : Measure E := by volume_tac)
    [IsFiniteMeasureOnCompacts μ] {p : ℝ≥0∞} {ε : ℝ} (hε : 0 < ε) {f : E → F}
    (h₁ : HasCompactSupport f) (h₂ : Continuous f) :
    ∃ (g : E → F), HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
    eLpNorm (f - g) p μ ≤ ENNReal.ofReal ε ∧ tsupport g ⊆ tsupport f := by
  rcases eq_or_ne p ∞ with rfl | hp
  · obtain ⟨g, hg₁, hg₂, hg₃⟩ := h₂.exists_contDiff_approx ⊤ (ε := fun _ ↦ ε) (by fun_prop)
      (by intro; positivity)
    refine ⟨g, h₁.mono hg₃, hg₁, ?_, closure_mono hg₃⟩
    rw [eLpNorm_exponent_top]
    refine eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ ?_)
    simpa [← dist_eq_norm_sub'] using (hg₂ x).le
    exact (h₂.sub hg₁.continuous).aestronglyMeasurable
  by_cases hf : f =ᵐ[μ] 0
  -- We will need that the support is non-empty, so we treat the trivial case `f = 0` first.
  · use 0
    refine ⟨HasCompactSupport.zero, contDiff_const, ?_, by simp⟩
    rw [eLpNorm_congr_ae (by simpa using hf)]
    simp
  have hs₁ : μ (tsupport f) ≠ ⊤ := h₁.measure_lt_top.ne
  have hs₂ : 0 < (μ <| tsupport f).toReal := by
    -- Since `f` is not the zero function `tsupport f` has positive measure
    rw [← Measure.measure_support_eq_zero_iff _] at hf
    exact toReal_pos (pos_mono (subset_tsupport f) (pos_of_ne_zero hf)).ne' hs₁
  set ε' := ε * (μ <| tsupport f).toReal ^ (-(1 / p.toReal)) with ε'_def
  have hε' : 0 < ε' := by positivity
  have hε₂ : ENNReal.ofReal ε' * μ (tsupport f) ^ (1 / p.toReal) ≤ ENNReal.ofReal ε := by
    rw [← ofReal_toReal hs₁, ofReal_rpow_of_pos hs₂, ← ofReal_mul hε'.le,
      ofReal_le_ofReal_iff hε.le, ε'_def, mul_assoc, ← Real.rpow_add hs₂, neg_add_cancel,
      Real.rpow_zero, mul_one]
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := h₂.exists_contDiff_approx ⊤ (ε := fun _ ↦ ε') (by fun_prop)
    (by intro; positivity)
  refine ⟨g, h₁.mono hg₃, hg₁, (eLpNorm_sub_le_of_dist_bdd μ hp
    (isClosed_tsupport f).measurableSet.nullMeasurableSet hε'.le
    (h₂.sub hg₁.continuous).aestronglyMeasurable ?_
    (subset_tsupport f) (hg₃.trans (subset_tsupport f))).trans hε₂, closure_mono hg₃⟩
  intro x
  rw [dist_comm]
  exact (hg₂ x).le

/-- Smooth ambient approximants can retain compact support strictly inside an open set. -/
theorem approx_on_open {U : Set E} (hU : IsOpen U)
    (μ : Measure U) [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : p ≠ ⊤) (hp₂ : 1 ≤ p)
    {f : U → F} (hf : MemLp f p μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ U ∧
      eLpNorm (f - fun x : U => g x) p μ ≤ ENNReal.ofReal ε := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  have hε₂ : 0 < ε / 2 := by positivity
  obtain ⟨g, hgs, hge, hgc, hgm⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hp (ENNReal.ofReal_pos.mpr hε₂).ne'
  let G : E → F := Subtype.val.extend g 0
  have hGs : HasCompactSupport G := hgs.extend_zero continuous_subtype_val
  have hGc : Continuous G := HasCompactSupport.continuous_extend_zero hU hgc hgs
  have hGu : tsupport G ⊆ U := (hgs.tsupport_extend_zero_subset continuous_subtype_val).trans
    (by rintro _ ⟨x, hx, rfl⟩; exact x.property)
  obtain ⟨k, hks, hkc, hke, hksG⟩ := smooth_approx_support
    (Measure.map Subtype.val μ) hε₂ hGs hGc (p := p)
  refine ⟨k, hks, hkc, hksG.trans hGu, ?_⟩
  have hext : ∀ x : U, G x = g x := fun x => Subtype.val_injective.extend_apply g 0 x
  have hke' : eLpNorm (g - fun x : U => k x) p μ ≤ ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_map_measure (hGc.sub hkc.continuous).aestronglyMeasurable
      measurable_subtype_coe.aemeasurable] at hke
    change eLpNorm (fun x : U => g x - k x) p μ ≤ _
    simpa only [comp_def, Pi.sub_apply, hext] using hke
  calc
    eLpNorm (f - fun x : U => k x) p μ =
        eLpNorm ((f - g) + (g - fun x : U => k x)) p μ := by congr 1; funext x; simp
    _ ≤ eLpNorm (f - g) p μ + eLpNorm (g - fun x : U => k x) p μ :=
      eLpNorm_add_le hp₂
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hge hke'
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε₂.le hε₂.le]; congr 1; ring

/-- Smooth ambient approximants can retain compact support strictly inside an open set. -/
theorem approx_on_embedding {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [R1Space A] [NormalSpace A] [LocallyCompactSpace A]
    {j : A → E} (hj : Topology.IsOpenEmbedding j)
    (μ : Measure A) [IsFiniteMeasure μ] [μ.Regular] {p : ℝ≥0∞} (hp : p ≠ ⊤) (hp₂ : 1 ≤ p)
    {f : A → F} (hf : MemLp f p μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ tsupport g ⊆ Set.range j ∧
      eLpNorm (f - fun x : A => g (j x)) p μ ≤ ENNReal.ofReal ε := by
  have hε₂ : 0 < ε / 2 := by positivity
  obtain ⟨g, hgs, hge, hgc, hgm⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le hp (ENNReal.ofReal_pos.mpr hε₂).ne'
  let G : E → F := j.extend g 0
  have hGs : HasCompactSupport G := hgs.extend_zero hj.continuous
  have hGc : Continuous G := by
    apply continuous_of_tsupport
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hgs.tsupport_extend_zero_subset hj.continuous hx
    rw [← hj.continuousAt_iff, extend_comp hj.injective]
    exact hgc.continuousAt
  have hGu : tsupport G ⊆ Set.range j :=
    (hgs.tsupport_extend_zero_subset hj.continuous).trans (Set.image_subset_range _ _)
  obtain ⟨k, hks, hkc, hke, hksG⟩ := smooth_approx_support
    (Measure.map j μ) hε₂ hGs hGc (p := p)
  refine ⟨k, hks, hkc, hksG.trans hGu, ?_⟩
  have hext : ∀ x : A, G (j x) = g x := fun x => hj.injective.extend_apply g 0 x
  have hke' : eLpNorm (g - fun x : A => k (j x)) p μ ≤ ENNReal.ofReal (ε / 2) := by
    rw [eLpNorm_map_measure (hGc.sub hkc.continuous).aestronglyMeasurable
      hj.continuous.measurable.aemeasurable] at hke
    change eLpNorm (fun x : A => g x - k (j x)) p μ ≤ _
    simpa only [comp_def, Pi.sub_apply, hext] using hke
  calc
    eLpNorm (f - fun x : A => k (j x)) p μ =
        eLpNorm ((f - g) + (g - fun x : A => k (j x))) p μ := by congr 1; funext x; simp
    _ ≤ eLpNorm (f - g) p μ + eLpNorm (g - fun x : A => k (j x)) p μ :=
      eLpNorm_add_le hp₂
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hge hke'
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε₂.le hε₂.le]; congr 1; ring

end DirichletWeylBound.OpenSetSmoothDensity
