module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveComplexL2Tests
import Mathlib.MeasureTheory.Function.ContinuousMapDense

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositiveWeightedL2Core
open Set MeasureTheory

abbrev Positive := Ioi (0 : ℝ)
instance : LocallyCompactSpace Positive := isOpen_Ioi.locallyCompactSpace

@[expose] def base : Measure Positive := (volume : Measure ℝ).comap Subtype.val

instance : IsFiniteMeasureOnCompacts base :=
  IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi)

/-- Continuous compact tests on the open positive axis. Their ambient extensions vanish near zero. -/
@[expose] def core : Submodule ℂ (Positive → ℂ) where
  carrier := {f | Continuous f ∧ HasCompactSupport f}
  zero_mem' := ⟨continuous_const, HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' c _f hf := ⟨hf.1.const_smul c, hf.2.smul_left⟩

lemma continuous (f : core) : Continuous f.val := f.property.1
lemma compact (f : core) : HasCompactSupport f.val := f.property.2

@[expose] def extend (f : core) : ℝ → ℂ := Subtype.val.extend f.val 0

lemma extend_apply (f : core) (x : Positive) : extend f x = f.val x :=
  Subtype.val_injective.extend_apply f.val 0 x

lemma continuous_extend (f : core) : Continuous (extend f) :=
  HasCompactSupport.continuous_extend_zero isOpen_Ioi (continuous f) (compact f)

lemma compact_extend (f : core) : HasCompactSupport (extend f) :=
  (compact f).extend_zero continuous_subtype_val

lemma positive_extend (f : core) : tsupport (extend f) ⊆ Ioi (0 : ℝ) :=
  ((compact f).tsupport_extend_zero_subset continuous_subtype_val).trans
    (by rintro _ ⟨x, hx, rfl⟩; exact x.property)

@[expose] def ambient (f : core) : PositiveComplexL2Tests.space :=
  ⟨extend f, continuous_extend f, compact_extend f, positive_extend f⟩

variable (μ : Measure Positive) [IsFiniteMeasureOnCompacts μ]

lemma memLp (f : core) : MemLp f.val 2 μ :=
  (continuous f).memLp_of_hasCompactSupport (compact f)

@[expose] def toLp : core →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (memLp μ f).toLp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toLp_ae (f : core) : (toLp μ f : Positive → ℂ) =ᵐ[μ] f.val :=
  (memLp μ f).coeFn_toLp

/-- Density is proved for the actual measure, rather than postulated for a packet completion. -/
theorem denseRange_toLp (ν : Measure Positive) [ν.Regular] : DenseRange (toLp ν) := by
  rw [Metric.denseRange_iff]
  intro F ε hε
  obtain ⟨g, hgc, hge, hg, hgm⟩ :=
    (Lp.memLp F).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  let G : core := ⟨g, hg, hgc⟩
  refine ⟨G, ?_⟩
  rw [Lp.dist_def]
  have he : eLpNorm ((F : Positive → ℂ) - (toLp ν G : Positive → ℂ)) 2 ν = eLpNorm ((F : Positive → ℂ) - g) 2 ν := by
    apply eLpNorm_congr_ae
    filter_upwards [toLp_ae ν G] with x hx
    simp only [Pi.sub_apply, hx]
    rfl
  rw [he]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hge).trans_lt
    (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; linarith)

/-- A continuous nonnegative density on the positive axis gives a locally finite exact measure. -/
theorem finiteOnCompacts_withDensity {w : Positive → ℝ} (hw : Continuous w)
    (hn : ∀ x, 0 ≤ w x) : IsFiniteMeasureOnCompacts (base.withDensity fun x => ENNReal.ofReal (w x)) := by
  constructor
  intro K hK
  rw [withDensity_apply _ hK.measurableSet]
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn)).mp
    (hw.continuousOn.integrableOn_compact hK).2

end DirichletWeylBound.PositiveWeightedL2Core
