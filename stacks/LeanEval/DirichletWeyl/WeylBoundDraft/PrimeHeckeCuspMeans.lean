module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspCommonPeriod
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeCuspBranch
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePeriodicZeroMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePeriodicZeroMean
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeSection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeCuspMeans
open MeasureTheory Complex PrimeHeckeRepresentatives PrimeHeckeCovariance PrimeHeckeSection
open CompactQuotientL2 CuspidalZeroMode CuspTailEnergy CuspScaling CuspNebentypus
open HyperbolicQuotient EffectiveNebentypus KloostermanCosets
variable (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q]

/-- Each genuine determinant-p branch has AE locally integrable zero-mean integer-period cusp slices. -/
theorem branch (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) (σ : KloostermanCosets.SL2) (i : Index p) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)), ∃ k : ℕ, 0 < k ∧
      Function.Periodic (slice (q := q) (fun z => representative χ f (PrimeHeckeAction.real p i • z)) σ y) (k:ℝ) ∧
      (∀ a b, IntervalIntegrable (slice (q := q) (fun z => representative χ f (PrimeHeckeAction.real p i • z)) σ y) volume a b) ∧
      (∫ x in (0:ℝ)..(k:ℝ), slice (q := q) (fun z => representative χ f (PrimeHeckeAction.real p i • z)) σ y x) = 0 := by
  obtain ⟨δ,A,B,b,hA,hB,h⟩ := PrimeHeckeCuspBranch.exists_affine p (q := q) σ i
  have ha : 0 < (A:ℝ)/(B:ℝ) := div_pos (by exact_mod_cast hA) (by exact_mod_cast hB)
  filter_upwards [AffinePeriodicZeroMean.ae_mul ha (OriginalCuspCommonPeriod.ae_period_zero χ f hf δ),
    ae_restrict_mem measurableSet_Ioi] with y hy hypos
  have he : slice (q := q) (fun z => representative χ f (PrimeHeckeAction.real p i • z)) σ y =
      fun x => slice (q := q) (representative χ f) δ ((A:ℝ)/B*y) ((A:ℝ)/B*x+b) := by
    funext x
    exact congrArg (representative χ f) (h x y hypos)
  rw [he]
  refine ⟨B*OriginalCuspCommonPeriod.period q,
    Nat.mul_pos hB OriginalCuspCommonPeriod.period_pos,
    AffinePeriodicZeroMean.periodic hB hy.1 b,
    AffinePeriodicZeroMean.intervalIntegrable hy.2.1 ha.ne' b,?_⟩
  exact AffinePeriodicZeroMean.integral_zero hA hB hy.1 hy.2.1 hy.2.2 b

/-- The literal original normalized finite Hecke expression has zero mean in every target singular cusp. -/
theorem transformed (hpq : p.Coprime q) (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) (σ : KloostermanCosets.SL2) (hs : Singular χ σ) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),
      IntegrableOn (slice (q := q) (PrimeHeckeSection.transformed p χ f) σ y) (Set.Ico (0:ℝ) 1) ∧
      (∫ x in Set.Ico (0:ℝ) 1, slice (q := q) (PrimeHeckeSection.transformed p χ f) σ y x) = 0 := by
  have hall := (ae_all_iff.mpr (fun i : Index p => branch p χ f hf σ i))
  filter_upwards [hall,ae_restrict_mem measurableSet_Ioi] with y hy hypos
  let g : Index p → ℝ → ℂ := fun i => slice (q := q)
    (fun z => representative χ f (PrimeHeckeAction.real p i • z)) σ y
  let c : Index p → ℂ := fun i => (Real.sqrt p:ℂ)⁻¹*weight p χ i
  have he : slice (q := q) (PrimeHeckeSection.transformed p χ f) σ y = fun x => ∑ i, c i*g i x := by
    funext x
    simp only [slice,PrimeHeckeSection.transformed,PrimeHeckeAction.apply,PrimeHeckeAction.sum,
      Finset.mul_sum,mul_assoc,g,c]
  rw [he]
  apply FinitePeriodicZeroMean.weighted_sum g c hy
  rw [← he]
  apply OriginalAllCuspZeroMode.slice_periodic χ _ σ hs hypos
  intro γ z
  rw [← gamma0Projection_smul,transformed_automorphic p hpq χ f,character_projection]

/-- No invariant-cusp assumption: actual all-cusp means establish the unchanged atlas predicate. -/
theorem aeZeroMode (hpq : p.Coprime q) (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    AEZeroMode χ (PrimeHeckeSection.transformed p χ f) := by
  intro i hi
  exact transformed p hpq χ f hf (RationalCuspAtlas.matrix i) hi

end DirichletWeylBound.PrimeHeckeCuspMeans
