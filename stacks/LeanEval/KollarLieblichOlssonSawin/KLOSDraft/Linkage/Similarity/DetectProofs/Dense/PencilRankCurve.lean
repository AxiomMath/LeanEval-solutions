module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilNeron
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCurve
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClosedPointCodimension
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.Restrict
public import StacksFrontier.Topology.Dimension.Euclidean
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Geometry of a smooth member `C_u` of the pencil (helpers for `PencilRank.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense.Rk

section

variable {C : Scheme.{u}} {K : Type u} [Field K] [IsIntegral C]

theorem not_isClosed_genericPoint (f : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f] :
    ¬ IsClosed ({genericPoint C} : Set C) := by
  intro hy
  have hdim : topologicalKrullDim C = ((1 : ℕ) : WithBot ℕ∞) :=
    AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 f
  have key : ∀ a : C, a = genericPoint C := fun a => by
    have := specializes_iff_mem_closure.1 (genericPoint_specializes a)
    rw [hy.closure_eq] at this
    exact this
  have hsub1 : Subsingleton C := ⟨fun a b => (key a).trans (key b).symm⟩
  haveI : T2Space C := inferInstance
  have h0 : topologicalKrullDim C = 0 := topologicalKrullDim_eq_zero_of_t2Space C
  rw [h0] at hdim
  exact absurd hdim (by norm_num)

theorem coheight_eq_one_of_isClosed (f : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f]
    (y : C) (hy : IsClosed ({y} : Set C)) : Order.coheight y = 1 := by
  have hdim : topologicalKrullDim C = ((1 : ℕ) : WithBot ℕ∞) :=
    AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 f
  have hne : y ≠ genericPoint C := by
    rintro rfl
    exact not_isClosed_genericPoint f hy
  have hlt : y < genericPoint C := AlgebraicGeometry.lt_genericPoint hne
  have h1 : (1 : ℕ∞) ≤ Order.coheight y := by
    exact le_trans le_add_self (Order.coheight_add_one_le hlt)
  have h2 : Order.coheight y ≤ 1 := by
    have := AlgebraicGeometry.coheight_le_topologicalKrullDim y
    rw [hdim] at this
    exact_mod_cast this
  exact le_antisymm h2 h1

end

end KLOS.Lsim.Dense.Rk

end
