module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationProjector
public import LeanEval.DirichletWeyl.WeylBoundDraft.LaplacianProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientGreen

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FinitePermutationSourceDifferential
open UpperHalfPlane Complex CompactQuotientGreen CompactEuclideanGreen
open CompactPoincareLaplacian CompactPoincareSeries
open scoped ContDiff
variable {R : Type*} [Fintype R] (H : Subgroup (Equiv.Perm R))

lemma smooth (F : R → ℍ → ℂ)
    (hF : ∀ r, ContDiffOn ℝ ∞ (coord (F r)) upper) (r : R) :
    ContDiffOn ℝ ∞ (coord (fun z => FinitePermutationProjector.project H (fun s => F s z) r)) upper := by
  change ContDiffOn ℝ ∞ (fun z => (Fintype.card H:ℂ)⁻¹ * ∑ g : H, coord (F (g.val r)) z) upper
  exact contDiffOn_const.mul (ContDiffOn.sum (fun g _ => hF (g.val r)))

/-- The actual original-source Laplacian commutes with the finite source-image average. -/
lemma Delta_project (F : R → ℍ → ℂ)
    (hF : ∀ r, ContDiffOn ℝ 2 (coord (F r)) upper) (r : R) (z : ℍ) :
    Delta (fun z => FinitePermutationProjector.project H (fun s => F s z) r) z =
      FinitePermutationProjector.project H (fun s => Delta (F s) z) r := by
  have hs (g : H) : ContDiffAt ℝ 2 (coord (F (g.val r))) (z:ℂ) :=
    (hF (g.val r)).contDiffAt (upper_open.mem_nhds z.im_pos)
  change hypLap (fun w => (Fintype.card H:ℂ)⁻¹ * ∑ g : H, coord (F (g.val r)) w) z = _
  rw [LaplacianProduct.hypLap_const_mul (ContDiffAt.sum (fun g _ => hs g)),
    hypLap_sum Finset.univ _ (fun g _ => hs g)]
  rfl

end DirichletWeylBound.FinitePermutationSourceDifferential
