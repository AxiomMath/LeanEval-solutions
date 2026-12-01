module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationJetProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfTauDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FinitePermutationWeightedJetProjection
open Complex EisensteinSpatialKernel
open TernaryThetaHalfTauDifferential TernaryThetaHalfSummandDifferential
open TernaryThetaSummandDifferential (weightLap)
variable {R : Type*} [Fintype R] (H : Subgroup (Equiv.Perm R))

/-- The actual half-integral-weight differential operator commutes with the genuine finite projector. -/
lemma weighted (odd : Bool) (f : R → ℕ → ℕ → Plane → ℂ)
    (hf : ∀ r j k p, 0 < p.2 → HasFDerivAt (f r j k)
      (gradient (f r (j+1) k p) (f r j (k+1) p)) p) (r : R) (u v : ℝ) (hv : 0 < v) :
    weightLap (weight odd) (normalizedJet odd
      (fun j k p => FinitePermutationProjector.project H (fun s => f s j k p) r)) u v =
      FinitePermutationProjector.project H (fun s => weightLap (weight odd) (normalizedJet odd (f s)) u v) r := by
  rw [weight_formula odd _ (FinitePermutationJetProjection.derivatives H f hf r) u v hv]
  simp_rw [weight_formula odd _ (hf _) u v hv]
  simp only [FinitePermutationProjector.project,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

end DirichletWeylBound.FinitePermutationWeightedJetProjection
