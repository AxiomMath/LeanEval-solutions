module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspBandRestriction
public import Mathlib.MeasureTheory.Measure.WithDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspWeightedBand
open MeasureTheory CuspBandMeasure CuspBandRestriction CompactQuotientL2 CuspidalZeroMode
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- Literal hyperbolic height measure on a compact band. -/
def height (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc a b)).withDensity (fun y => ENNReal.ofReal (1/y^2))

/-- Actual normalized cusp rectangle with density dx dy/y². -/
def band (a b : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ico (0:ℝ) 1)).prod (height a b)

/-- Positive compact bands have uniformly bounded density. -/
theorem height_le {a b : ℝ} (ha : 0 < a) :
    height a b ≤ ENNReal.ofReal (1/a^2) • volume.restrict (Set.Icc a b) := by
  rw [height,← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  apply ENNReal.ofReal_le_ofReal
  exact one_div_le_one_div_of_le (sq_pos_of_pos ha) (sq_le_sq₀ ha.le (ha.le.trans hy.1) |>.mpr hy.1)

/-- Finiteness uses the true positive lower endpoint. -/
theorem finite_height {a b : ℝ} (ha : 0 < a) : IsFiniteMeasure (height a b) :=
  by
    have := (volume.restrict (Set.Icc a b)).smul_finite (c := ENNReal.ofReal (1/a^2)) ENNReal.ofReal_ne_top
    exact isFiniteMeasure_of_le (ENNReal.ofReal (1/a^2) • volume.restrict (Set.Icc a b)) (height_le ha)

/-- The weighted rectangle is dominated by the original unweighted cusp band. -/
theorem band_le {a b : ℝ} (ha : 0 < a) :
    band a b ≤ ENNReal.ofReal (1/a^2) • bandMeasure a b := by
  have := finite_height (b := b) ha
  have := (volume.restrict (Set.Icc a b)).smul_finite (c := ENNReal.ofReal (1/a^2)) ENNReal.ofReal_ne_top
  have h := Measure.prod_mono (μ := volume.restrict (Set.Ico (0:ℝ) 1)) le_rfl (height_le (b := b) ha)
  simpa only [band,bandMeasure,Measure.prod_smul_right] using h

/-- The literal original cusp pullback lies in weighted local L². -/
theorem memLp_pull (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    MemLp (pull (q := q) (representative χ f) σ) 2 (band a b) :=
  ((CuspBandRestriction.memLp_pull χ f σ ha hab).smul_measure ENNReal.ofReal_ne_top).mono_measure (band_le ha)

/-- Exact identification of the product band with hyperbolic density on the unweighted band. -/
theorem band_eq_withDensity (a b : ℝ) :
    band a b = (bandMeasure a b).withDensity (fun p => ENNReal.ofReal (1/p.2^2)) := by
  exact prod_withDensity_right (by fun_prop)

end DirichletWeylBound.CuspWeightedBand
