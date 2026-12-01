module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Geom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField

set_option maxSynthPendingDepth 3

/-!
# A normal projective variety with `k` algebraically closed in `K(X)` is geometrically irreducible

Proved version of `KLOS.Bertini.Tuple.isGeometricallyIrreducible_of_npvar`.  Via the Stacks
criterion (`geometricallyIrreducible_tfae_functionField`) it suffices that `k` has trivial
separable closure in the residue field at the generic point, which is the function field.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS

universe u

namespace KLOS.Bertini.Tuple.Proved

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem isGeometricallyIrreducible_of_npvar {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) :
    GeometricallyIrreducible f := by
  haveI := hX.irreducible
  haveI := hX.isIntegral
  have hξ : IsGenericPoint (genericPoint X) Set.univ := genericPoint_spec X
  have tfae := geometricallyIrreducible_tfae_functionField k X f (genericPoint X) hξ
  letI : Algebra k (X.residueField (genericPoint X)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation (genericPoint X)).hom.toAlgebra
  refine (tfae.out 1 3).2 ?_
  rw [eq_bot_iff]
  intro y hy
  have hres := X.residue_surjective (genericPoint X)
  obtain ⟨a, rfl⟩ := hres y
  letI := functionFieldAlgebra f
  let φ : X.functionField →ₐ[k] X.residueField (genericPoint X) :=
    { (X.residue (genericPoint X)).hom with
      commutes' := fun c => by
        show (X.residue (genericPoint X)).hom
            ((X.presheaf.germ ⊤ (genericPoint X) trivial).hom
              (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c))) = _
        rfl }
  have hinj : Function.Injective φ := (X.residue (genericPoint X)).hom.injective
  have halg : IsAlgebraic k (φ a) := (mem_separableClosure_iff.1 hy).isIntegral.isAlgebraic
  rw [isAlgebraic_algHom_iff φ hinj] at halg
  obtain ⟨c, rfl⟩ := hX.algClosed a halg
  exact ⟨c, (φ.commutes c)⟩

end KLOS.Bertini.Tuple.Proved

end
