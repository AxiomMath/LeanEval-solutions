module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspQuotientEnds
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactOrbitMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspChartMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspidalCoreMass
open MeasureTheory HyperbolicQuotient CuspCompactCore CuspQuotientEnds
open scoped ENNReal Pointwise
variable {q : ℕ} [NeZero q]

/-- Every point outside the genuine cusp ends has an effective translate in the actual core. -/
theorem exists_effective_core {Y : ℝ} (hY : 0 ≤ Y) (z : UpperHalfPlane)
    (hz : z ∉ ends (q := q) Y) :
    ∃ g : effectiveGamma0 q, g • z ∈ coreCover q Y := by
  obtain ⟨g,hg⟩ := outside_ends_compact_cover hY z hz
  refine ⟨gamma0Projection q g,?_⟩
  rw [gamma0Projection_smul]
  exact hg

/-- Actual compact core mass dominates the quotient mass outside ALL normalized cusp ends. -/
theorem outside_lintegral_le {Y : ℝ} (hY : 0 ≤ Y)
    (f : UpperHalfPlane → ℝ≥0∞) (hfm : Measurable f)
    (hf : ∀ g : effectiveGamma0 q, ∀ z, f (g • z) = f z) :
    (∫⁻ z in gamma0Domain q ∩ (ends (q := q) Y)ᶜ, f z) ≤
      ∫⁻ z in coreCover q Y, f z := by
  let K := coreCover q Y
  have hK : MeasurableSet K := (coreCover_compact Y).measurableSet
  have hp := (gamma0Domain_fundamental q).lintegral_eq_tsum'' (K.indicator f)
  rw [lintegral_indicator hK] at hp
  have hm (g : effectiveGamma0 q) : Measurable (fun z : UpperHalfPlane => K.indicator f (g • z)) :=
    (hfm.indicator hK).comp (measurable_const_smul g)
  rw [hp,← lintegral_tsum (fun g => (hm g).aemeasurable)]
  rw [Set.inter_comm (gamma0Domain q),← Measure.restrict_restrict (ends_open Y).measurableSet.compl,
    ← lintegral_indicator (ends_open Y).measurableSet.compl]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ (ends (q := q) Y)ᶜ
  · rw [Set.indicator_of_mem hz]
    obtain ⟨g,hg⟩ := exists_effective_core hY z hz
    calc
      f z = K.indicator f (g • z) := by rw [Set.indicator_of_mem hg,hf]
      _ ≤ _ := ENNReal.le_tsum (f := fun a : effectiveGamma0 q => K.indicator f (a • z)) g
  · rw [Set.indicator_of_notMem hz]
    exact bot_le

/-- Exact division of the ORIGINAL quotient density into its core and true tail parts. -/
theorem quotient_split (Y : ℝ) (f : UpperHalfPlane → ℝ≥0∞) :
    (∫⁻ z in gamma0Domain q, f z) =
      (∫⁻ z in gamma0Domain q ∩ (ends (q := q) Y)ᶜ, f z) +
      ∫⁻ z in gamma0Domain q ∩ ends (q := q) Y, f z := by
  have h := lintegral_add_compl f (ends_open (q := q) Y).measurableSet
    (μ := volume.restrict (gamma0Domain q))
  rw [Measure.restrict_restrict (ends_open Y).measurableSet,
    Measure.restrict_restrict (ends_open Y).measurableSet.compl] at h
  simpa only [Set.inter_comm,add_comm] using h.symm

/-- No quotient mass is discarded in passing to a genuine compact upstairs localization. -/
theorem quotient_le_core_add_tail {Y : ℝ} (hY : 0 ≤ Y)
    (f : UpperHalfPlane → ℝ≥0∞) (hfm : Measurable f)
    (hf : ∀ g : effectiveGamma0 q, ∀ z, f (g • z) = f z) :
    (∫⁻ z in gamma0Domain q, f z) ≤
      (∫⁻ z in coreCover q Y, f z) +
      ∫⁻ z in gamma0Domain q ∩ ends (q := q) Y, f z := by
  rw [quotient_split Y f]
  exact add_le_add (outside_lintegral_le hY f hfm hf) le_rfl

end DirichletWeylBound.CuspidalCoreMass
