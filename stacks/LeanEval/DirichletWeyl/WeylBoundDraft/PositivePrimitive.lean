module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PositivePrimitive
open Set MeasureTheory
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal primitive anchored at the fixed positive height one. -/
@[expose] def primitive (g : ℝ → E) (y : ℝ) : E := ∫ t in (1:ℝ)..y, g t

omit [NormedSpace ℝ E] in
theorem intervalIntegrable {g : ℝ → E} (hg : LocallyIntegrableOn g (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable g volume a b := by
  exact (hg.integrableOn_compact_subset
    (fun _ hy => lt_of_lt_of_le (lt_min ha hb) hy.1) isCompact_uIcc).intervalIntegrable

/-- No continuity of the integrand is needed for continuity of its actual primitive. -/
theorem continuousAt {g : ℝ → E} (hg : LocallyIntegrableOn g (Ioi 0))
    {x : ℝ} (hx : 0 < x) : ContinuousAt (primitive g) x := by
  let a := min 1 x / 2
  let b := max 1 x + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hax : a < x := by dsimp [a]; linarith [min_le_right (1:ℝ) x]
  have hxb : x < b := by dsimp [b]; linarith [le_max_right (1:ℝ) x]
  have hab : a ≤ b := le_trans hax.le hxb.le
  have hb : 0 < b := lt_trans hx hxb
  have h1 : (1:ℝ) ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    constructor
    · dsimp [a]; linarith [min_le_left (1:ℝ) x]
    · dsimp [b]; linarith [le_max_left (1:ℝ) x]
  have hc := intervalIntegral.continuousOn_primitive_interval' (intervalIntegrable hg ha hb) h1
  change ContinuousAt (fun y => ∫ t in (1:ℝ)..y, g t) x
  apply hc.continuousAt
  rw [uIcc_of_le hab]
  exact Icc_mem_nhds hax hxb

theorem continuousOn {g : ℝ → E} (hg : LocallyIntegrableOn g (Ioi 0)) :
    ContinuousOn (primitive g) (Ioi 0) := fun _ hx => (continuousAt hg hx).continuousWithinAt

theorem locallyIntegrableOn {g : ℝ → E} (hg : LocallyIntegrableOn g (Ioi 0)) :
    LocallyIntegrableOn (primitive g) (Ioi 0) :=
  (continuousOn hg).locallyIntegrableOn measurableSet_Ioi

/-- Continuous integrands give the genuine pointwise derivative on the positive half-line. -/
theorem hasDerivAt [CompleteSpace E] {g : ℝ → E} (hg : ContinuousOn g (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (primitive g) (g x) x := by
  apply intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable (hg.locallyIntegrableOn measurableSet_Ioi) zero_lt_one hx)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hg x hx
  · exact hg.continuousAt (Ioi_mem_nhds hx)

/-- A.e. equal locally integrable integrands have identical actual primitives at positive heights. -/
theorem congr {g h : ℝ → E} (he : g =ᵐ[volume.restrict (Ioi (0:ℝ))] h)
    {x : ℝ} (hx : 0 < x) : primitive g x = primitive h x := by
  apply intervalIntegral.integral_congr_ae_restrict
  exact he.filter_mono (ae_mono (Measure.restrict_mono
    (fun _ hy => lt_of_lt_of_le (lt_min zero_lt_one hx) (uIoc_subset_uIcc hy).1) le_rfl))

end DirichletWeylBound.PositivePrimitive
