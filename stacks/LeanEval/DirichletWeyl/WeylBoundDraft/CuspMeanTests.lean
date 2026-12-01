module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspBandRestriction
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMeanTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTailEnergy
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspBandMeasure
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspMeanTests
open MeasureTheory CuspBandMeasure CuspBandRestriction CuspidalZeroMode CompactQuotientL2
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- A bounded local test of the actual horizontal cusp mean on a measurable vertical set. -/
def test (χ : DirichletCharacter ℂ q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : Set ℝ) (hs : MeasurableSet s) :
    DomainL2 q →L[ℂ] ℂ :=
  (ProductMeanTests.test (volume.restrict (Set.Ico (0:ℝ) 1)) (volume.restrict (Set.Icc a b)) s hs).comp
    (restriction χ σ ha hab)

/-- Exact a.e. horizontal identity for the bounded restriction map. -/
theorem slices_ae (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᵐ y ∂volume.restrict (Set.Icc a b),
      (fun x => restriction χ σ ha hab f (x,y)) =ᵐ[volume.restrict (Set.Ico (0:ℝ) 1)]
        CuspTailEnergy.slice (q := q) (representative χ f) σ y := by
  have hm : MeasurableSet {p : ℝ × ℝ | restriction χ σ ha hab f p =
      pull (q := q) (representative χ f) σ p} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      (measurable_pull (measurable_representative χ f) σ)
  exact (Measure.ae_ae_comm hm).mp ((Measure.ae_prod_iff_ae_ae hm).mp (restriction_ae χ f σ ha hab))

theorem means_ae (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᵐ y ∂volume.restrict (Set.Icc a b),
      (∫ x in Set.Ico (0:ℝ) 1, restriction χ σ ha hab f (x,y)) =
        ∫ x in Set.Ico (0:ℝ) 1, CuspTailEnergy.slice (q := q) (representative χ f) σ y x := by
  filter_upwards [slices_ae χ f σ ha hab] with y hy
  exact integral_congr_ae hy

/-- Local integrability of the genuine horizontal means follows from L² and Fubini. -/
theorem slices_integrable (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᵐ y ∂volume.restrict (Set.Icc a b),
      IntegrableOn (CuspTailEnergy.slice (q := q) (representative χ f) σ y) (Set.Ico (0:ℝ) 1) := by
  filter_upwards [slices_ae χ f σ ha hab,ProductMeanTests.slices_integrable
    (volume.restrict (Set.Ico (0:ℝ) 1)) (volume.restrict (Set.Icc a b)) (restriction χ σ ha hab f)] with y he hi
  exact (integrable_congr he).mp hi

/-- The bounded test is literally the original cusp mean integrated on the band and test set. -/
theorem test_apply (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : Set ℝ) (hs : MeasurableSet s) :
    test χ σ ha hab s hs f = ∫ y in s, (∫ x in Set.Ico (0:ℝ) 1,
      CuspTailEnergy.slice (q := q) (representative χ f) σ y x) ∂volume.restrict (Set.Icc a b) := by
  exact (ProductMeanTests.test_apply (volume.restrict (Set.Ico (0:ℝ) 1))
    (volume.restrict (Set.Icc a b)) s hs (restriction χ σ ha hab f)).trans
    (integral_congr_ae ((means_ae χ f σ ha hab).filter_mono (ae_mono Measure.restrict_le_self)))

/-- Exact characterization against existing actual coordinates, not a redefinition by closure. -/
theorem mean_zero_iff (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (σ : KloostermanCosets.SL2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∀ᵐ y ∂volume.restrict (Set.Icc a b),
      (∫ x in Set.Ico (0:ℝ) 1, CuspTailEnergy.slice (q := q) (representative χ f) σ y x) = 0) ↔
    ∀ s, ∀ hs : MeasurableSet s, test χ σ ha hab s hs f = 0 := by
  have he : (∀ᵐ y ∂volume.restrict (Set.Icc a b),
      (∫ x in Set.Ico (0:ℝ) 1, restriction χ σ ha hab f (x,y)) = 0) ↔
      (∀ᵐ y ∂volume.restrict (Set.Icc a b),
      (∫ x in Set.Ico (0:ℝ) 1, CuspTailEnergy.slice (q := q) (representative χ f) σ y x) = 0) := by
    constructor
    · intro h
      filter_upwards [h,means_ae χ f σ ha hab] with y hy he
      exact he.symm.trans hy
    · intro h
      filter_upwards [h,means_ae χ f σ ha hab] with y hy he
      exact he.trans hy
  exact he.symm.trans (ProductMeanTests.mean_zero_iff
    (volume.restrict (Set.Ico (0:ℝ) 1)) (volume.restrict (Set.Icc a b)) (restriction χ σ ha hab f))

end DirichletWeylBound.CuspMeanTests
