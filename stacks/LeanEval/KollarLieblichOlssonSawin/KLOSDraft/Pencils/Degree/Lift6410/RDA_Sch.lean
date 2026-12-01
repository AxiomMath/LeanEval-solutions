module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.RDA_Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.CurveSide.ResidueSum
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree

set_option maxSynthPendingDepth 3

/-!
# Scheme-level glue for `RDG.fibre_weighted_card`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Classical

universe u

namespace KLOS.Lift6410.RDG

theorem residueAlgebra_eq {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    KLOS.residueAlgebra f x = (fieldToResidue f x).hom.toAlgebra := by
  unfold KLOS.residueAlgebra fieldToResidue fieldToStalk
  congr 1

theorem ptsDeg_eq_finsum {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (Z : Set X) :
    KLOS.ptsDeg f Z = ∑ᶠ z ∈ Z, Stacks.EtaleCohomology.residueDegree f z := by
  unfold KLOS.ptsDeg Stacks.EtaleCohomology.residueDegree
  rw [← finsum_set_coe_eq_finsum_mem]
  refine finsum_congr fun z => ?_
  rw [residueAlgebra_eq]

theorem finrank_eq_finsum_residueDegree {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (R : CommRingCat.{u}) [Algebra k R] [IsReduced R]
    [Module.Finite k R] (ψ : Spec R ⟶ X) [IsPreimmersion ψ]
    (h : ψ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    Module.finrank k R = ∑ᶠ x ∈ Set.range ψ, Stacks.EtaleCohomology.residueDegree f x := by
  have heq : (algebraMap k R).toAlgebra = ‹Algebra k R› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [← ptsDeg_eq_finsum, ← KLOS.finsum_finrank_residueField_eq_ptsDeg_range ψ f]
  have key := KLOS.finrank_eq_finsum_residueField_spec R (algebraMap k R) (by rw [heq]; infer_instance)
  rw [heq] at key
  rw [key]
  refine finsum_congr fun w => ?_
  rw [h]

end KLOS.Lift6410.RDG

end
