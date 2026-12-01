module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspBandMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspGradientNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspBandPoincare
open MeasureTheory CuspBandMeasure CuspBandRestriction CuspTailEnergy CuspSliceMeanError
open CompactQuotientL2 CuspHorizontalPoincare RationalCuspAtlas CuspNebentypus
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- Squared norm of the true singular mean; nonsingular cusps retain no artificial error. -/
def error (χ : DirichletCharacter ℂ q) (i : Orbits q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (f : DomainL2 q) : ℝ := by
  classical
  exact if Singular χ (matrix i) then ‖CuspMeanL2.averaging χ (matrix i) ha hab f‖ ^ 2 else 0

theorem error_nonneg (χ : DirichletCharacter ℂ q) (i : Orbits q)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (f : DomainL2 q) : 0 ≤ error χ i ha hab f := by
  classical
  unfold error
  split_ifs <;> positivity

/-- Mean-error integrability and exact nonnegative norm identity for a genuine representative. -/
theorem mean_error_mass (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hFm : Measurable F)
    (hFA : ∀ g : HyperbolicQuotient.effectiveGamma0 q, ∀ z,
      F (g • z) = EffectiveNebentypus.character χ g * F z)
    (hFL : MemLp F 2 (volume.restrict (HyperbolicQuotient.gamma0Domain q)))
    (i : Orbits q) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AEMeasurable (fun y => ENNReal.ofReal (meanError χ F i y)) (volume.restrict (Set.Icc a b)) ∧
      (∫⁻ y in Set.Icc a b, ENNReal.ofReal (meanError χ F i y)) =
        ENNReal.ofReal (error χ i ha hab (hFL.toLp F)) := by
  classical
  by_cases hi : Singular χ (matrix i)
  · let m := CuspMeanL2.averaging χ (matrix i) ha hab (hFL.toLp F)
    have he : (fun y => ENNReal.ofReal (‖m y‖ ^ 2)) =ᵐ[volume.restrict (Set.Icc a b)]
        (fun y => ENNReal.ofReal (meanError χ F i y)) := by
      filter_upwards [CuspMeanL2.averaging_representative χ F hFm hFA hFL (matrix i) ha hab] with y hy
      simp only [meanError, ite_eq_left hi]
      rw [show m y = _ from hy]
    refine ⟨(((Lp.stronglyMeasurable m).measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable).congr he, ?_⟩
    rw [← lintegral_congr_ae he, L2MassControl.lintegral_sq_norm]
    simp only [error, ite_eq_left hi]
    rfl
  · simp only [meanError, error, ite_eq_right hi, ENNReal.ofReal_zero, lintegral_zero]
    exact ⟨aemeasurable_const, trivial⟩

/-- Arbitrary smooth approximants satisfy a genuine finite-band Poincaré estimate,
with the L² norm of their actual mean as an explicit error. -/
theorem band_bound (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hFm : Measurable F)
    (hFA : ∀ g : HyperbolicQuotient.effectiveGamma0 q, ∀ z,
      F (g • z) = EffectiveNebentypus.character χ g * F z)
    (hFL : MemLp F 2 (volume.restrict (HyperbolicQuotient.gamma0Domain q)))
    (hF : ∀ g : CongruenceSubgroup.Gamma0 q, ∀ z,
      F (g • z) = KloostermanCosets.nebentypus χ g * F z)
    (i : Orbits q) {b : ℝ} (hb : 1 ≤ b)
    (hs : ∀ y ∈ Set.Icc (1:ℝ) b, ContDiff ℝ 1 (slice (q := q) F (matrix i) y)) :
    ENNReal.ofReal (‖restriction χ (matrix i) zero_lt_one hb (hFL.toLp F)‖ ^ 2) ≤
      ENNReal.ofReal (2 * atlasConstant χ) * tailEnergy (q := q) F (matrix i) 1 +
        ENNReal.ofReal (2 * error χ i zero_lt_one hb (hFL.toLp F)) := by
  have hA : 0 ≤ 2 * atlasConstant χ := mul_nonneg (by norm_num) (atlasConstant_nonneg χ)
  have hm := mean_error_mass χ F hFm hFA hFL i zero_lt_one hb
  rw [CuspBandMass.restriction_density χ F hFm hFA hFL (matrix i) zero_lt_one hb hs]
  calc
    _ ≤ ∫⁻ y in Set.Icc (1:ℝ) b, ENNReal.ofReal (2 * atlasConstant χ) *
        ENNReal.ofReal (energyDensity (q := q) F (matrix i) y) +
          ENNReal.ofReal (2:ℝ) * ENNReal.ofReal (meanError χ F i y) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ← ENNReal.ofReal_add (mul_nonneg hA (energyDensity_nonneg F (matrix i) y))
          (mul_nonneg (by norm_num) (meanError_nonneg χ F i y))]
      exact ENNReal.ofReal_le_ofReal (density_bound χ F hF i (zero_lt_one.trans_le hy.1) (hs y hy))
    _ = ENNReal.ofReal (2 * atlasConstant χ) *
        (∫⁻ y in Set.Icc (1:ℝ) b, ENNReal.ofReal (energyDensity (q := q) F (matrix i) y)) +
          ENNReal.ofReal (2 * error χ i zero_lt_one hb (hFL.toLp F)) := by
      have hmm : AEMeasurable (fun y => ENNReal.ofReal (2:ℝ) * ENNReal.ofReal (meanError χ F i y)) (volume.restrict (Set.Icc (1:ℝ) b)) := by
        simpa only [Pi.mul_apply] using! (aemeasurable_const.mul hm.1)
      rw [lintegral_add_right' _ hmm,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hm.2]
      simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      apply mul_le_mul' le_rfl
      rw [← restrict_Ioc_eq_restrict_Icc]
      exact lintegral_mono_set Set.Ioc_subset_Ioi_self

end DirichletWeylBound.CuspBandPoincare
