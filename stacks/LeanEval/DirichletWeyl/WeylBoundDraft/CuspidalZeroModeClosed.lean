module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalSmoothTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspChartMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspHorizontalPoincare
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTailEnergy
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspMeanTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveHeightExhaustion
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCuspAtlas
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientL2
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspidalZeroModeClosed
open MeasureTheory CuspMeanTests CuspidalZeroMode PositiveHeightExhaustion CuspNebentypus
open RationalCuspAtlas CompactQuotientL2
variable {q : ℕ} [NeZero q]

/-- The original AEZeroMode predicate is exactly the common kernel of genuine local mean tests.
The bands form a countable exhaustion; the cusp restriction is imposed only at singular cusps. -/
theorem mem_iff_tests (χ : DirichletCharacter ℂ q) (f : DomainL2 q) :
    f ∈ zeroModeSubmodule χ ↔ ∀ i : Orbits q, Singular χ (matrix i) → ∀ n : ℕ,
      ∀ s : Set ℝ, ∀ hs : MeasurableSet s,
        test χ (matrix i) (lower_pos n) (lower_le_upper n) s hs f = 0 := by
  change AEZeroMode χ (representative χ f) ↔ _
  constructor
  · intro h i hi n
    apply (mean_zero_iff χ f (matrix i) (lower_pos n) (lower_le_upper n)).mp
    exact ((PositiveHeightExhaustion.ae_iff _).mp (h i hi) n).mono (fun _ hy => hy.2)
  · intro h i hi
    apply (PositiveHeightExhaustion.ae_iff _).mpr
    intro n
    have hz := (mean_zero_iff χ f (matrix i) (lower_pos n) (lower_le_upper n)).mpr (h i hi n)
    filter_upwards [hz,slices_integrable χ f (matrix i) (lower_pos n) (lower_le_upper n)] with y hy hint
    exact ⟨hint,hy⟩

/-- Explicit closed-kernel intersection for the existing, unchanged cuspidal submodule. -/
theorem set_eq_iInter (χ : DirichletCharacter ℂ q) :
    (zeroModeSubmodule χ : Set (DomainL2 q)) = ⋂ i : Orbits q, ⋂ (_ : Singular χ (matrix i)),
      ⋂ n : ℕ, ⋂ s : Set ℝ, ⋂ hs : MeasurableSet s,
        (test χ (matrix i) (lower_pos n) (lower_le_upper n) s hs) ⁻¹' {0} := by
  ext f
  simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff]
  exact mem_iff_tests χ f

/-- The precise all-positive-height zero-mode submodule is closed in the original quotient L². -/
theorem isClosed (χ : DirichletCharacter ℂ q) :
    IsClosed (zeroModeSubmodule χ : Set (DomainL2 q)) := by
  rw [set_eq_iInter]
  exact isClosed_iInter (fun i => isClosed_iInter (fun _ => isClosed_iInter (fun n =>
    isClosed_iInter (fun s => isClosed_iInter (fun hs =>
      isClosed_singleton.preimage (test χ (matrix i) (lower_pos n) (lower_le_upper n) s hs).continuous)))))

/-- The actual cuspidal Hilbert subspace, with carrier exactly the original AEZeroMode definition. -/
def closedSubmodule (χ : DirichletCharacter ℂ q) : ClosedSubmodule ℂ (DomainL2 q) :=
  ⟨zeroModeSubmodule χ,isClosed χ⟩

instance complete (χ : DirichletCharacter ℂ q) : CompleteSpace (closedSubmodule χ) := inferInstance

theorem mem_closed_iff (χ : DirichletCharacter ℂ q) (f : DomainL2 q) :
    f ∈ closedSubmodule χ ↔ AEZeroMode χ (representative χ f) := Iff.rfl

/-- Actual horizontal means are well defined almost everywhere at every positive height,
including at nonsingular cusps; only the vanishing constraint distinguishes singular cusps. -/
theorem slices_integrable_all (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (σ : KloostermanCosets.SL2) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)),
      IntegrableOn (CuspTailEnergy.slice (q := q) (representative χ f) σ y) (Set.Ico (0:ℝ) 1) := by
  apply (PositiveHeightExhaustion.ae_iff _).mpr
  exact fun n => slices_integrable χ f σ (lower_pos n) (lower_le_upper n)

/-- The closed Hilbert subspace retains the full actual representative-independent predicate. -/
theorem mem_closed_iff_representative (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hFm : Measurable F)
    (hFA : ∀ g : HyperbolicQuotient.effectiveGamma0 q, ∀ z,
      F (g • z) = EffectiveNebentypus.character χ g * F z)
    (hFL : MemLp F 2 (volume.restrict (HyperbolicQuotient.gamma0Domain q))) :
    hFL.toLp F ∈ closedSubmodule χ ↔ AEZeroMode χ F :=
  mem_iff_representative χ F hFm hFA hFL

/-- Actual consumer: the previously proved smooth tail inequality applies on the newly proved
closed cuspidal Hilbert space, with the same genuine horizontal energy and all cusp modes. -/
theorem smooth_tail_bound (χ : DirichletCharacter ℂ q) (f : closedSubmodule χ)
    (F : UpperHalfPlane → ℂ) (hFm : Measurable F)
    (hF : ∀ g : CongruenceSubgroup.Gamma0 q, ∀ z, F (g • z) = KloostermanCosets.nebentypus χ g * F z)
    (hFL : MemLp F 2 (volume.restrict (HyperbolicQuotient.gamma0Domain q)))
    (hf : hFL.toLp F = f.val)
    (hs : ∀ i : Orbits q, ∀ y > (1:ℝ), ContDiff ℝ 1 (CuspTailEnergy.slice (q := q) F (matrix i) y))
    {Y : ℝ} (hY : 1 ≤ Y) :
    CuspChartMass.quotientTail f.val Y ≤ ENNReal.ofReal (CuspHorizontalPoincare.atlasConstant χ / Y^2) *
      ∑ i : Orbits q, CuspTailEnergy.tailEnergy (q := q) F (matrix i) 1 := by
  rw [← hf]
  apply CuspidalSmoothTail.quotient_tail_bound χ F hFm hF hFL _ hs hY
  rw [hf]
  exact f.property

end DirichletWeylBound.CuspidalZeroModeClosed
