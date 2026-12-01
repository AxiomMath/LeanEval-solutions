module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveWeightedL2Core
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.KLHilbertMeasures
open Set MeasureTheory PositiveWeightedL2Core

/-- The exact weighted measure on the positive subtype, with no logarithmic normalization hidden. -/
@[expose] def weighted (w : ℝ → ℝ) : Measure Positive :=
  base.withDensity (fun x => ENNReal.ofReal (w x))

lemma integral_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} (hw : Continuous (fun x : Positive => w x))
    (hn : ∀ x : Positive, 0 ≤ w x) (f : ℝ → E) :
    (∫ x : Positive, f x ∂weighted w) = ∫ x : ℝ in Ioi 0, w x • f x := by
  rw [weighted, integral_withDensity_eq_integral_toReal_smul
    hw.measurable.ennreal_ofReal (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (hn _)]
  exact integral_subtype_comap measurableSet_Ioi (fun x => w x • f x)

lemma integrable_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ} (hw : Continuous (fun x : Positive => w x))
    (hn : ∀ x : Positive, 0 ≤ w x) (f : ℝ → E) :
    Integrable (fun x : Positive => f x) (weighted w) ↔
      IntegrableOn (fun x : ℝ => w x • f x) (Ioi 0) := by
  rw [weighted, integrable_withDensity_iff_integrable_smul'
    hw.measurable.ennreal_ofReal (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (hn _)]
  exact (integrableOn_iff_comap_subtypeVal (μ := volume) (f := fun x : ℝ => w x • f x) measurableSet_Ioi).symm

@[expose] def spectralWeight (t : ℝ) : ℝ := (2 / Real.pi ^ 2) * t * Real.sinh (Real.pi * t)
@[expose] def spatialWeight (x : ℝ) : ℝ := 1 / x

lemma continuous_spectralWeight : Continuous (fun t : Positive => spectralWeight t) := by
  unfold spectralWeight
  fun_prop

lemma spectralWeight_pos (t : Positive) : 0 < spectralWeight t := by
  unfold spectralWeight
  exact mul_pos (mul_pos (by positivity) t.property)
    (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos t.property))

lemma continuous_spatialWeight : Continuous (fun x : Positive => spatialWeight x) := by
  exact continuous_const.div continuous_subtype_val (fun x => ne_of_gt x.property)

lemma spatialWeight_pos (x : Positive) : 0 < spatialWeight x := one_div_pos.mpr x.property

/-- Conventional spectral Plancherel measure `(2/pi²) t sinh(pi*t) dt` on `t>0`. -/
@[expose] def spectral : Measure Positive := weighted spectralWeight
/-- Conventional spatial measure `dx/x` on `x>0`. -/
@[expose] def spatial : Measure Positive := weighted spatialWeight

instance : IsFiniteMeasureOnCompacts spectral :=
  finiteOnCompacts_withDensity continuous_spectralWeight (fun t => (spectralWeight_pos t).le)
instance : IsFiniteMeasureOnCompacts spatial :=
  finiteOnCompacts_withDensity continuous_spatialWeight (fun x => (spatialWeight_pos x).le)

abbrev Hspec := Lp ℂ 2 spectral
abbrev Hspace := Lp ℂ 2 spatial

lemma integral_spectral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ t : Positive, f t ∂spectral) = ∫ t : ℝ in Ioi 0, spectralWeight t • f t :=
  integral_weighted continuous_spectralWeight (fun t => (spectralWeight_pos t).le) f

lemma integral_spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x : Positive, f x ∂spatial) = ∫ x : ℝ in Ioi 0, spatialWeight x • f x :=
  integral_weighted continuous_spatialWeight (fun x => (spatialWeight_pos x).le) f

lemma integrable_spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    Integrable (fun x : Positive => f x) spatial ↔
      IntegrableOn (fun x : ℝ => spatialWeight x • f x) (Ioi 0) :=
  integrable_weighted continuous_spatialWeight (fun x => (spatialWeight_pos x).le) f

/-- Compact continuous packets supported away from zero are dense for the actual spectral measure. -/
theorem dense_spectral : DenseRange (toLp spectral) := denseRange_toLp spectral

theorem dense_spatial : DenseRange (toLp spatial) := denseRange_toLp spatial

end DirichletWeylBound.KLHilbertMeasures
