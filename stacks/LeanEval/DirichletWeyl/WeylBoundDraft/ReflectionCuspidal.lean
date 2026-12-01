module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionCuspCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalAllCuspZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicReflection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ReflectionCuspidal
open UpperHalfPlane HyperbolicQuotient EffectiveNebentypus ReflectionMatrix ReflectionCuspCoordinates
open MeasureTheory CompactQuotientL2 CuspidalZeroMode ReflectionDomainMass CuspNebentypus
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual reflected representative is cuspidal at the full chosen atlas. -/
lemma transformed_zero (F : DomainL2 q) (hF : F ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    AEZeroMode χ (transformed χ F) := by
  intro i hs
  let σ := RationalCuspAtlas.matrix i
  have hs' := singular_sl χ σ hs
  filter_upwards [OriginalAllCuspZeroMode.original χ F hF (sl σ) hs',
    ae_restrict_mem measurableSet_Ioi] with y hy hyp
  have hp := OriginalAllCuspZeroMode.slice_periodic χ (F := representative χ F) (fun g z => by
    rw [← gamma0Projection_smul,representative_automorphic,character_projection]) (sl σ) hs' hyp
  have he : CuspTailEnergy.slice (q := q) (transformed χ F) σ y =
      fun x => CuspTailEnergy.slice (representative χ F) (sl σ) y (-x) :=
    funext (slice (representative χ F) σ hyp)
  change IntegrableOn (CuspTailEnergy.slice (q := q) (transformed χ F) σ y) _ ∧ _
  rw [he]
  exact ⟨PeriodicReflection.integrable hp hy.1,(PeriodicReflection.integral hp).trans hy.2⟩

/-- Genuine preservation of the original closed cuspidal subspace, with no PDE or eigenvector premise. -/
lemma preserves (F : DomainL2 q) (hF : F ∈ CuspidalZeroModeClosed.closedSubmodule χ) :
    OriginalReflection.operator χ F ∈ CuspidalZeroModeClosed.closedSubmodule χ := by
  change AEZeroMode χ (representative χ (OriginalReflection.operator χ F))
  exact (aeZeroMode_congr χ (measurable_representative χ _) (measurable_transformed χ F)
    (OriginalReflection.operator_representative χ F)).mpr (transformed_zero χ F hF)

end DirichletWeylBound.ReflectionCuspidal
