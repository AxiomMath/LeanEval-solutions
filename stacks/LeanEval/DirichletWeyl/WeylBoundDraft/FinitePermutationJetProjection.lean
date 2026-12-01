module
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationProjector
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlaneJetSeries
import all LeanEval.DirichletWeyl.WeylBoundDraft.PlaneJetSeries

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FinitePermutationJetProjection
open Complex EisensteinSpatialKernel
variable {R : Type*} [Fintype R] (H : Subgroup (Equiv.Perm R))

/-- Finite source-image averaging commutes with the genuine target derivatives. -/
lemma derivatives (f : R → ℕ → ℕ → Plane → ℂ)
    (hf : ∀ r j k p, 0 < p.2 → HasFDerivAt (f r j k)
      (gradient (f r (j+1) k p) (f r j (k+1) p)) p) (r : R) :
    ∀ j k p, 0 < p.2 →
      HasFDerivAt (fun x => FinitePermutationProjector.project H (fun s => f s j k x) r)
        (gradient (FinitePermutationProjector.project H (fun s => f s (j+1) k p) r)
          (FinitePermutationProjector.project H (fun s => f s j (k+1) p) r)) p := by
  intro j k p hp
  have h := (HasFDerivAt.sum (u := Finset.univ)
    (fun g _ => hf ((g : H).val r) j k p hp)).const_mul (Fintype.card H : ℂ)⁻¹
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · apply ContinuousLinearMap.ext
    intro v
    simp only [FinitePermutationProjector.project, smul_apply, sum_apply, smul_eq_mul,
      gradient_apply, Finset.sum_add_distrib, ←Finset.mul_sum]
    ring
  · simp only [FinitePermutationProjector.project, Finset.sum_apply]

end DirichletWeylBound.FinitePermutationJetProjection
