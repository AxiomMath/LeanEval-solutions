module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspFourierPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspBandRestriction
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMeanL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspFourierMode
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspBandRestriction
open CuspBandMeasure CuspFourierPhase
open scoped ENNReal Topology
variable {q : ℕ} [NeZero q]

local instance horizontal_probability : IsProbabilityMeasure (volume.restrict (Set.Ico (0:ℝ) 1)) := ⟨by simp⟩

/-- Literal original cusp pullback multiplied by the negative integer Fourier phase. -/
def weightedPull (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) (p : ℝ × ℝ) : ℂ :=
  phase (-n) p.1 * pull (q := q) (representative χ f) σ p

/-- The genuine coefficient, retaining the original quotient representative. -/
def mode (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) (y : ℝ) : ℂ :=
  ∫ x in Set.Ico (0:ℝ) 1, weightedPull χ f σ n (x,y)

theorem measurable_weightedPull (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) : Measurable (weightedPull χ f σ n) :=
  (((CuspFourierPhase.smooth (-n)).continuous.measurable).comp measurable_fst).mul
    (measurable_pull (measurable_representative χ f) σ)

theorem norm_weightedPull (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) (p : ℝ × ℝ) :
    ‖weightedPull χ f σ n p‖ = ‖pull (q := q) (representative χ f) σ p‖ := by
  rw [weightedPull, norm_mul, norm_phase, one_mul]

theorem memLp_weightedPull (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    MemLp (weightedPull χ f σ n) 2 (bandMeasure a b) :=
  (memLp_pull χ f σ ha hab).congr_norm (measurable_weightedPull χ f σ n).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => (norm_weightedPull χ f σ n p).symm))

/-- Every actual Fourier coefficient is locally L², uniformly in the integer frequency. -/
theorem memLp_mode (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    MemLp (mode χ f σ n) 2 (volume.restrict (Set.Icc a b)) := by
  let hf := memLp_weightedPull χ f σ n ha hab
  exact (memLp_congr_ae (ProductMeanL2.mean_congr _ _ hf.coeFn_toLp)).mp
    (ProductMeanL2.memLp_mean (volume.restrict (Set.Ico (0:ℝ) 1))
      (volume.restrict (Set.Icc a b)) (hf.toLp _))

/-- Actual Fourier coefficient mass obeys the original compact-band quotient bound. -/
theorem mass_mode_le (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ y in Set.Icc a b, ENNReal.ofReal (‖mode χ f σ n y‖^2)) ≤
      ENNReal.ofReal (massConstant (q := q) (b := b) σ ha * ‖f‖^2) := by
  let hf := memLp_weightedPull χ f σ n ha hab
  have he := ProductMeanL2.mean_congr (volume.restrict (Set.Ico (0:ℝ) 1))
    (volume.restrict (Set.Icc a b)) hf.coeFn_toLp
  have h := ProductMeanL2.mass_le (volume.restrict (Set.Ico (0:ℝ) 1))
    (volume.restrict (Set.Icc a b)) (hf.toLp _)
  have hl : (∫⁻ y in Set.Icc a b, ENNReal.ofReal
      (‖ProductMeanL2.mean (volume.restrict (Set.Ico (0:ℝ) 1)) (hf.toLp _) y‖^2)) =
      ∫⁻ y in Set.Icc a b, ENNReal.ofReal (‖mode χ f σ n y‖^2) :=
    lintegral_congr_ae (he.fun_comp (fun z : ℂ => ENNReal.ofReal (‖z‖^2)))
  have hmass := (hl.symm.le.trans h).trans_eq
    (L2MassControl.lintegral_sq_norm (hf.toLp _)).symm
  have hr : (∫⁻ p, ENNReal.ofReal (‖hf.toLp _ p‖^2) ∂bandMeasure a b) =
      ∫⁻ p, ENNReal.ofReal (‖pull (q := q) (representative χ f) σ p‖^2) ∂bandMeasure a b := by
    apply lintegral_congr_ae
    filter_upwards [hf.coeFn_toLp] with p hp
    rw [hp,norm_weightedPull]
  exact (hmass.trans_eq hr).trans (mass_le χ f σ ha hab)

theorem locallyIntegrableOn_mode (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) (n : ℤ) :
    LocallyIntegrableOn (mode χ f σ n) (Set.Ioi (0:ℝ)) := by
  intro y hy
  refine ⟨Set.Icc (y/2) (y+1), ?_, ?_⟩
  · exact nhdsWithin_le_nhds (Icc_mem_nhds (by change 0 < y at hy; linarith) (by linarith))
  · exact (memLp_mode χ f σ n (by change 0 < y at hy; linarith)
      (by change 0 < y at hy; linarith)).integrable (by norm_num)

end DirichletWeylBound.CuspFourierMode
