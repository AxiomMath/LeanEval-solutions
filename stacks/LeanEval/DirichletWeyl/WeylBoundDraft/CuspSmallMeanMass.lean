module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspSmallBandMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMeanL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalMeanPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspSmallMeanMass
open MeasureTheory CuspBandMeasure CuspBandRestriction CuspidalZeroMode CompactQuotientL2
open scoped ENNReal ComplexConjugate
variable {q : ℕ} [NeZero q]

local instance horizontal_probability : IsProbabilityMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) := ⟨by simp⟩

/-- Exact original mean, including conjugation and interval endpoints. -/
theorem mean_eq (F : UpperHalfPlane → ℂ) (σ : KloostermanCosets.SL2) (y : ℝ) :
    HorizontalMeanPairing.mean (fun z => F (CuspScaling.scaling q σ • z)) y =
      conj (ProductMeanL2.mean (volume.restrict (Set.Ico (0:ℝ) 1)) (pull (q := q) F σ) y) := by
  unfold HorizontalMeanPairing.mean ProductMeanL2.mean pull
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),← integral_Ico_eq_integral_Ioc,integral_conj]

/-- Squared mass of the literal original horizontal mean grows at most like a^-2 on dyadic bands. -/
theorem exists_mean_mass_bound (σ : KloostermanCosets.SL2) : ∃ C : ℝ, 0 < C ∧
    ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ (χ : DirichletCharacter ℂ q) (f : DomainL2 q),
      (∫⁻ y in Set.Icc a (2*a), ENNReal.ofReal
        (‖HorizontalMeanPairing.mean (fun z => representative χ f (CuspScaling.scaling q σ • z)) y‖^2)) ≤
        ENNReal.ofReal (C/a^2*‖f‖^2) := by
  obtain ⟨C,hC,hb⟩ := CuspSmallBandMass.exists_mass_bound (q := q) σ
  refine ⟨C,hC,?_⟩
  intro a ha ha1 χ f
  let r := restriction χ σ ha (by linarith : a ≤ 2*a) f
  have hr : r =ᵐ[bandMeasure a (2*a)] pull (q := q) (representative χ f) σ := restriction_ae χ f σ ha (by linarith)
  have he := ProductMeanL2.mean_congr (volume.restrict (Set.Ico (0:ℝ) 1))
    (volume.restrict (Set.Icc a (2*a))) hr
  calc
    _ = ∫⁻ y in Set.Icc a (2*a), ENNReal.ofReal
        (‖ProductMeanL2.mean (volume.restrict (Set.Ico (0:ℝ) 1)) r y‖^2) := by
      apply lintegral_congr_ae
      filter_upwards [he] with y hy
      rw [mean_eq,Complex.norm_conj,hy]
    _ ≤ ENNReal.ofReal (‖r‖^2) := ProductMeanL2.mass_le _ _ r
    _ = ∫⁻ p, ENNReal.ofReal (‖pull (q := q) (representative χ f) σ p‖^2) ∂bandMeasure a (2*a) := by
      rw [← L2MassControl.lintegral_sq_norm r]
      exact lintegral_congr_ae (hr.mono (fun _ h => congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖^2)) h))
    _ ≤ _ := hb a ha ha1 χ f

end DirichletWeylBound.CuspSmallMeanMass
