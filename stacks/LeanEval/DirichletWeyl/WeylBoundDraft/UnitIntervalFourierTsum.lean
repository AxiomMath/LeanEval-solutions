module
public import LeanEval.DirichletWeyl.WeylBoundDraft.UnitIntervalFourier

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.UnitIntervalFourier
open Complex MeasureTheory CuspFourierPhase

private lemma integrable_phase_mul {g : ℝ → ℂ} (n : ℤ)
    (hg : IntegrableOn g (Set.Ico (0:ℝ) 1)) :
    IntegrableOn (fun x => phase n x * g x) (Set.Ico (0:ℝ) 1) := by
  refine hg.bdd_mul (c := 1) ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by unfold phase frequency; fun_prop))
  · exact Filter.Eventually.of_forall fun x => by simp [norm_phase]

private lemma hasSum_coeff_aux {ι : Type*} [Countable ι] (f : ι → ℝ → ℂ) (n : ℤ)
    (hsum : Summable fun i => ∫ x in Set.Ico (0:ℝ) 1, ‖f i x‖)
    (hint : ∀ i, IntegrableOn (f i) (Set.Ico 0 1)) :
    HasSum (fun i => coeff (f i) n)
      (∫ x in Set.Ico (0:ℝ) 1, ∑' i, phase (-n) x * f i x) := by
  refine hasSum_integral_of_summable_integral_norm
    (F := fun i x => phase (-n) x * f i x) (fun i => integrable_phase_mul _ (hint i)) ?_
  simpa [norm_phase] using hsum

/-- The Fourier coefficient commutes with a summable (in `L¹`) sum. -/
theorem coeff_tsum {ι : Type*} [Countable ι] (f : ι → ℝ → ℂ) (n : ℤ)
    (hmeas : ∀ i, AEStronglyMeasurable (f i) (volume.restrict (Set.Ico 0 1)))
    (hsum : Summable fun i => ∫ x in Set.Ico (0:ℝ) 1, ‖f i x‖)
    (hint : ∀ i, IntegrableOn (f i) (Set.Ico 0 1)) :
    coeff (fun x => ∑' i, f i x) n = ∑' i, coeff (f i) n := by
  have _ := hmeas
  rw [(hasSum_coeff_aux f n hsum hint).tsum_eq, coeff]
  congr 1
  funext x
  exact (tsum_mul_left (a := phase (-n) x)).symm

/-- The family of coefficients is summable. -/
theorem summable_coeff {ι : Type*} [Countable ι] (f : ι → ℝ → ℂ) (n : ℤ)
    (hsum : Summable fun i => ∫ x in Set.Ico (0:ℝ) 1, ‖f i x‖)
    (hint : ∀ i, IntegrableOn (f i) (Set.Ico 0 1)) :
    Summable fun i => coeff (f i) n :=
  (hasSum_coeff_aux f n hsum hint).summable

private lemma integral_norm_le {g : ℝ → ℂ} {M : ℝ} (hc : ContinuousOn g (Set.Icc 0 1))
    (hb : ∀ x ∈ Set.Ico (0:ℝ) 1, ‖g x‖ ≤ M) :
    ∫ x in Set.Ico (0:ℝ) 1, ‖g x‖ ≤ M := by
  have hi : IntegrableOn (fun x => ‖g x‖) (Set.Ico (0:ℝ) 1) :=
    (hc.norm.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  calc ∫ x in Set.Ico (0:ℝ) 1, ‖g x‖ ≤ ∫ _ in Set.Ico (0:ℝ) 1, M :=
        setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Ico hb
    _ = M := by simp

private lemma summable_of_bd {ι : Type*} (f : ι → ℝ → ℂ) (M : ι → ℝ) (hM : Summable M)
    (hbd : ∀ i x, x ∈ Set.Ico (0:ℝ) 1 → ‖f i x‖ ≤ M i)
    (hcont : ∀ i, ContinuousOn (f i) (Set.Icc 0 1)) :
    Summable fun i => ∫ x in Set.Ico (0:ℝ) 1, ‖f i x‖ := by
  refine Summable.of_norm_bounded hM fun i => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
  exact integral_norm_le (hcont i) (hbd i)

/-- Version with a uniform summable majorant and continuity on `[0,1]`. -/
theorem coeff_tsum_of_bound {ι : Type*} [Countable ι] (f : ι → ℝ → ℂ) (n : ℤ)
    (M : ι → ℝ) (hM : Summable M)
    (hbd : ∀ i x, x ∈ Set.Ico (0:ℝ) 1 → ‖f i x‖ ≤ M i)
    (hcont : ∀ i, ContinuousOn (f i) (Set.Icc 0 1)) :
    coeff (fun x => ∑' i, f i x) n = ∑' i, coeff (f i) n :=
  coeff_tsum f n
    (fun i => ((hcont i).mono Set.Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico)
    (summable_of_bd f M hM hbd hcont)
    (fun i => (hcont i).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)

/-- Summability of the coefficients under a uniform summable majorant. -/
theorem summable_coeff_of_bound {ι : Type*} [Countable ι] (f : ι → ℝ → ℂ) (n : ℤ)
    (M : ι → ℝ) (hM : Summable M)
    (hbd : ∀ i x, x ∈ Set.Ico (0:ℝ) 1 → ‖f i x‖ ≤ M i)
    (hcont : ∀ i, ContinuousOn (f i) (Set.Icc 0 1)) :
    Summable fun i => coeff (f i) n :=
  summable_coeff f n (summable_of_bd f M hM hbd hcont)
    (fun i => (hcont i).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)

end DirichletWeylBound.UnitIntervalFourier
