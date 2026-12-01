module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspMeanL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspSliceMeanError
public import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspBandMass
open MeasureTheory CuspBandMeasure CuspBandRestriction CuspTailEnergy
open CompactQuotientL2
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- The actual local restriction norm is exactly the unweighted normalized chart mass. -/
theorem restriction_mass (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ENNReal.ofReal (‖restriction χ σ ha hab f‖ ^ 2) =
      ∫⁻ y in Set.Icc a b, ∫⁻ x in Set.Ico (0:ℝ) 1,
        ENNReal.ofReal (‖slice (q := q) (CuspidalZeroMode.representative χ f) σ y x‖ ^ 2) := by
  rw [← L2MassControl.lintegral_sq_norm]
  calc
    _ = ∫⁻ p, ENNReal.ofReal (‖pull (q := q) (CuspidalZeroMode.representative χ f) σ p‖ ^ 2) ∂bandMeasure a b := by
      apply lintegral_congr_ae
      filter_upwards [restriction_ae χ f σ ha hab] with p hp
      rw [hp]
    _ = _ := lintegral_prod_symm' _
      (((measurable_pull (CuspidalZeroMode.measurable_representative χ f) σ).norm.pow_const 2).ennreal_ofReal)

/-- The same exact mass identity for any genuine measurable equivariant representative. -/
theorem restriction_mass_representative (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hFm : Measurable F)
    (hFA : ∀ g : HyperbolicQuotient.effectiveGamma0 q, ∀ z,
      F (g • z) = EffectiveNebentypus.character χ g * F z)
    (hFL : MemLp F 2 (volume.restrict (HyperbolicQuotient.gamma0Domain q)))
    (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ENNReal.ofReal (‖restriction χ σ ha hab (hFL.toLp F)‖ ^ 2) =
      ∫⁻ y in Set.Icc a b, ∫⁻ x in Set.Ico (0:ℝ) 1,
        ENNReal.ofReal (‖slice (q := q) F σ y x‖ ^ 2) := by
  rw [← L2MassControl.lintegral_sq_norm]
  calc
    _ = ∫⁻ p, ENNReal.ofReal (‖pull (q := q) F σ p‖ ^ 2) ∂bandMeasure a b := by
      apply lintegral_congr_ae
      filter_upwards [restriction_representative χ F hFm hFA hFL σ ha hab] with p hp
      rw [hp]
    _ = _ := lintegral_prod_symm' _ (((measurable_pull hFm σ).norm.pow_const 2).ennreal_ofReal)

/-- Smooth slice mass is the same genuine nonnegative integral. -/
theorem slice_mass (F : UpperHalfPlane → ℂ) (σ : KloostermanCosets.SL2) (y : ℝ)
    (hs : ContDiff ℝ 1 (slice (q := q) F σ y)) :
    (∫⁻ x in Set.Ico (0:ℝ) 1, ENNReal.ofReal (‖slice (q := q) F σ y x‖ ^ 2)) =
      ENNReal.ofReal (massDensity (q := q) F σ y) := by
  have hi : IntegrableOn (fun x => ‖slice (q := q) F σ y x‖ ^ 2) (Set.Ico (0:ℝ) 1) :=
    (hs.continuous.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rfl

/-- The smooth finite band is measured by the original local L² restriction. -/
theorem restriction_density (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hFm : Measurable F)
    (hFA : ∀ g : HyperbolicQuotient.effectiveGamma0 q, ∀ z,
      F (g • z) = EffectiveNebentypus.character χ g * F z)
    (hFL : MemLp F 2 (volume.restrict (HyperbolicQuotient.gamma0Domain q)))
    (σ : KloostermanCosets.SL2) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : ∀ y ∈ Set.Icc a b, ContDiff ℝ 1 (slice (q := q) F σ y)) :
    ENNReal.ofReal (‖restriction χ σ ha hab (hFL.toLp F)‖ ^ 2) =
      ∫⁻ y in Set.Icc a b, ENNReal.ofReal (massDensity (q := q) F σ y) := by
  rw [restriction_mass_representative χ F hFm hFA hFL σ ha hab]
  apply setLIntegral_congr_fun measurableSet_Icc
  exact fun y hy => slice_mass F σ y (hs y hy)

end DirichletWeylBound.CuspBandMass
