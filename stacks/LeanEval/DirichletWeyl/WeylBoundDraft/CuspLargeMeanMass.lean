module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspLargeTransporterCount
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspSmallMeanMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspLargeMeanMass
open MeasureTheory CuspBandMeasure CuspBandRestriction CuspidalZeroMode CompactQuotientL2
open scoped ENNReal ComplexConjugate
variable {q : ℕ} [NeZero q]

local instance horizontal_probability : IsProbabilityMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) := ⟨by simp⟩

/-- The actual large-band squared-mass constant grows at most like the sixth power. -/
theorem exists_massConstant_bound (σ : KloostermanCosets.SL2) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, ∀ ha : 1 ≤ a,
      massConstant (q := q) (b := 2*a) σ (zero_lt_one.trans_le ha) ≤ C*a^6 := by
  obtain ⟨C,hC,hb⟩ := CuspLargeTransporterCount.exists_card_bound (q := q) σ
  refine ⟨4*C,by positivity,?_⟩
  intro a ha
  unfold massConstant
  calc
    _ ≤ (2*a)^2*(C*a^4) := mul_le_mul_of_nonneg_left (hb a ha) (sq_nonneg _)
    _ = _ := by ring

/-- Genuine original quotient L2 mass in a large normalized cusp band. -/
theorem exists_mass_bound (σ : KloostermanCosets.SL2) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, 1 ≤ a → ∀ (χ : DirichletCharacter ℂ q) (f : DomainL2 q),
      (∫⁻ p, ENNReal.ofReal (‖pull (q := q) (representative χ f) σ p‖^2) ∂bandMeasure a (2*a)) ≤
        ENNReal.ofReal (C*a^6*‖f‖^2) := by
  obtain ⟨C,hC,hb⟩ := exists_massConstant_bound (q := q) σ
  refine ⟨C,hC,?_⟩
  intro a ha χ f
  apply (mass_le χ f σ (zero_lt_one.trans_le ha) (by linarith : a ≤ 2*a)).trans
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hb a ha) (sq_nonneg _))

/-- Literal original horizontal mean mass grows at most sextically on large dyadic bands. -/
theorem exists_mean_mass_bound (σ : KloostermanCosets.SL2) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, 1 ≤ a → ∀ (χ : DirichletCharacter ℂ q) (f : DomainL2 q),
      (∫⁻ y in Set.Icc a (2*a), ENNReal.ofReal
        (‖HorizontalMeanPairing.mean (fun z => representative χ f (CuspScaling.scaling q σ • z)) y‖^2)) ≤
        ENNReal.ofReal (C*a^6*‖f‖^2) := by
  obtain ⟨C,hC,hb⟩ := exists_mass_bound (q := q) σ
  refine ⟨C,hC,?_⟩
  intro a ha χ f
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let r := restriction χ σ ha0 (by linarith : a ≤ 2*a) f
  have hr : r =ᵐ[bandMeasure a (2*a)] pull (q := q) (representative χ f) σ := restriction_ae χ f σ ha0 (by linarith)
  have he := ProductMeanL2.mean_congr (volume.restrict (Set.Ico (0:ℝ) 1))
    (volume.restrict (Set.Icc a (2*a))) hr
  calc
    _ = ∫⁻ y in Set.Icc a (2*a), ENNReal.ofReal
        (‖ProductMeanL2.mean (volume.restrict (Set.Ico (0:ℝ) 1)) r y‖^2) := by
      apply lintegral_congr_ae
      filter_upwards [he] with y hy
      rw [CuspSmallMeanMass.mean_eq,Complex.norm_conj,hy]
    _ ≤ ENNReal.ofReal (‖r‖^2) := ProductMeanL2.mass_le _ _ r
    _ = ∫⁻ p, ENNReal.ofReal (‖pull (q := q) (representative χ f) σ p‖^2) ∂bandMeasure a (2*a) := by
      rw [← L2MassControl.lintegral_sq_norm r]
      exact lintegral_congr_ae (hr.mono (fun _ h => congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖^2)) h))
    _ ≤ _ := hb a ha χ f

end DirichletWeylBound.CuspLargeMeanMass
