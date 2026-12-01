module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField

set_option maxSynthPendingDepth 3

/-!
# Geometric irreducibility ⇒ `k` algebraically closed in `K(y)` (Leaf 4)

Converse direction of the argument in `KLOSDraft/Bertini/Tuple/Proved/GeomIrrNPVar.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS

universe u

namespace KLOS.P648.Hodge

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))

theorem kAlgClosedAt_of_GI_proof [CharZero k] (y : X)
    (h : GeometricallyIrreducible ((Stacks.Chow.integralComponentAt y).subschemeι ≫ f)) :
    KAlgClosedAt f y := by
  unfold KAlgClosedAt
  set Y := (Stacks.Chow.integralComponentAt y).subscheme with hY
  haveI hI : IsIntegral Y := Stacks.Chow.isIntegral_integralComponentAt y
  set g := (Stacks.Chow.integralComponentAt y).subschemeι ≫ f with hg
  have hξ : IsGenericPoint (genericPoint Y) Set.univ := genericPoint_spec Y
  have tfae := geometricallyIrreducible_tfae_functionField k Y g (genericPoint Y) hξ
  letI : Algebra k (Y.residueField (genericPoint Y)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ Y.Γevaluation (genericPoint Y)).hom.toAlgebra
  have hsep := (tfae.out 1 3).1 h
  letI := functionFieldAlgebra g
  let φ : Y.functionField →ₐ[k] Y.residueField (genericPoint Y) :=
    { (Y.residue (genericPoint Y)).hom with
      commutes' := fun c => by
        show (Y.residue (genericPoint Y)).hom
            ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom
              (g.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c))) = _
        rfl }
  have hinj : Function.Injective φ := (Y.residue (genericPoint Y)).hom.injective
  intro a ha
  have halg : IsAlgebraic k (φ a) := (isAlgebraic_algHom_iff φ hinj).2 ha
  haveI : PerfectField k := PerfectField.ofCharZero
  have hs : φ a ∈ separableClosure k (Y.residueField (genericPoint Y)) :=
    mem_separableClosure_iff.mpr
      (PerfectField.separable_of_irreducible (minpoly.irreducible halg.isIntegral))
  rw [hsep] at hs
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hs
  exact ⟨c, hinj (by rw [← hc]; exact (φ.commutes c))⟩

end KLOS.P648.Hodge

end
