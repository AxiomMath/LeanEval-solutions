module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualFrickeDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.Conjugation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompletedKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeOrientedMoment
open Complex MeasureTheory
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- The actual cusp-zero spectral orientation: density at chi,t times the inverse-character sixth. -/
def naturalSixth (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  ActualFrickeDensity.actualDensity χ t*‖(χ⁻¹).LFunction (CompletedKernel.centralPoint t)‖^6

lemma central_ne_one (t : ℝ) : CompletedKernel.centralPoint t≠1 := by
  intro h
  have h := congrArg Complex.re h
  norm_num [CompletedKernel.centralPoint] at h

/-- Exact continued-L conjugation with the actual reflected critical parameter. -/
lemma inverse_central (χ : DirichletCharacter ℂ q) (t : ℝ) :
    (χ⁻¹).LFunction (CompletedKernel.centralPoint t)=
      conj (χ.LFunction (CompletedKernel.centralPoint (-t))) := by
  rw [LFunction_inv_eq_conj χ (central_ne_one t),CompletedKernel.central_conj]

lemma norm_inverse_central (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖(χ⁻¹).LFunction (CompletedKernel.centralPoint t)‖=
      ‖χ.LFunction (CompletedKernel.centralPoint (-t))‖ := by
  rw [inverse_central,norm_conj]

lemma naturalSixth_eq_reflected (χ : DirichletCharacter ℂ q) (t : ℝ) :
    naturalSixth χ t=ActualFrickeDensity.actualDensity χ t*
      ‖χ.LFunction (CompletedKernel.centralPoint (-t))‖^6 := by
  rw [naturalSixth,norm_inverse_central]

lemma nonneg (χ : DirichletCharacter ℂ q) (t : ℝ) : 0≤naturalSixth χ t :=
  mul_nonneg (ActualFrickeDensity.nonneg χ t) (by positivity)

lemma intervalIntegrable (χ : DirichletCharacter ℂ q) (a b : ℝ) :
    IntervalIntegrable (naturalSixth χ) volume a b :=
  ActualFrickeDensity.intervalIntegrable_mul χ _
    (Submission.AnalyticBasics.continuous_sixth_power (χ⁻¹)) a b

lemma integrableOn_Icc (χ : DirichletCharacter ℂ q) (a b : ℝ) :
    IntegrableOn (naturalSixth χ) (Set.Icc a b) := by
  have h := (intervalIntegrable_iff').mp (intervalIntegrable χ a b)
  apply h.mono_set
  intro t ht
  exact ⟨(min_le_left a b).trans ht.1,ht.2.trans (le_max_right a b)⟩

lemma measurable (χ : DirichletCharacter ℂ q) : Measurable (naturalSixth χ) :=
  (ActualFrickeDensity.measurable χ).mul
    (Submission.AnalyticBasics.continuous_sixth_power (χ⁻¹)).measurable

end DirichletWeylBound.FrickeOrientedMoment
