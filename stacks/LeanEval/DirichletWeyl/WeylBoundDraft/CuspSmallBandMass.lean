module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTransporterCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspSmallBandMass
open MeasureTheory CuspBandMeasure CuspBandRestriction CuspidalZeroMode CompactQuotientL2
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- The actual compact orbit multiplicity gives a quadratic reciprocal-height band constant. -/
theorem exists_massConstant_bound (σ : KloostermanCosets.SL2) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, ∀ ha : 0 < a, a ≤ 1 → massConstant (q := q) (b := 2*a) σ ha ≤ C/a^2 := by
  obtain ⟨C,hC,hb⟩ := CuspTransporterCount.exists_card_bound (q := q) σ
  refine ⟨4*C,by positivity,?_⟩
  intro a ha ha1
  unfold massConstant
  calc
    _ ≤ (2*a)^2*(C/a^4) := mul_le_mul_of_nonneg_left (hb a ha ha1) (sq_nonneg _)
    _ = _ := by field_simp;ring

/-- Genuine squared mass of any original quotient L2 class in the actual small-height cusp band. -/
theorem exists_mass_bound (σ : KloostermanCosets.SL2) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ (χ : DirichletCharacter ℂ q) (f : DomainL2 q),
      (∫⁻ p, ENNReal.ofReal (‖pull (q := q) (representative χ f) σ p‖^2) ∂bandMeasure a (2*a)) ≤
        ENNReal.ofReal (C/a^2*‖f‖^2) := by
  obtain ⟨C,hC,hb⟩ := exists_massConstant_bound (q := q) σ
  refine ⟨C,hC,?_⟩
  intro a ha ha1 χ f
  apply (mass_le χ f σ ha (by linarith : a ≤ 2*a)).trans
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hb a ha ha1) (sq_nonneg _))

end DirichletWeylBound.CuspSmallBandMass
