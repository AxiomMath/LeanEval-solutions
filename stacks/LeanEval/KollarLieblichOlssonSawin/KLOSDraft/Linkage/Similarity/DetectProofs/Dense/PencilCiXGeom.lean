module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Geometric irreducibility gives "`k` algebraically closed in `K(Z)`" (char 0)

Converse of `Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar`: used to produce the
`algClosed` field of `NPVar` for the surface `S` from geometric irreducibility of `S`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS

universe u

namespace KLOS.Lsim.Dense.CiX

theorem algClosed_of_geometricallyIrreducible {k : Type u} [Field k] [CharZero k]
    {Z : Scheme.{u}} [IsIntegral Z] (g : Z ⟶ Spec (.of k)) [GeometricallyIrreducible g] :
    letI := functionFieldAlgebra g
    ∀ a : Z.functionField, IsAlgebraic k a → a ∈ Set.range (algebraMap k Z.functionField) := by
  have hξ : IsGenericPoint (genericPoint Z) Set.univ := genericPoint_spec Z
  have tfae := geometricallyIrreducible_tfae_functionField k Z g (genericPoint Z) hξ
  letI : Algebra k (Z.residueField (genericPoint Z)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ Z.Γevaluation (genericPoint Z)).hom.toAlgebra
  have hsep : separableClosure k (Z.residueField (genericPoint Z)) = ⊥ :=
    (tfae.out 1 3).1 (by infer_instance)
  intro a ha
  letI := functionFieldAlgebra g
  let φ : Z.functionField →ₐ[k] Z.residueField (genericPoint Z) :=
    { (Z.residue (genericPoint Z)).hom with
      commutes' := fun c => by
        show (Z.residue (genericPoint Z)).hom
            ((Z.presheaf.germ ⊤ (genericPoint Z) trivial).hom
              (g.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c))) = _
        rfl }
  have hinj : Function.Injective φ := (Z.residue (genericPoint Z)).hom.injective
  have hφa : IsAlgebraic k (φ a) := (isAlgebraic_algHom_iff φ hinj).2 ha
  have hs : φ a ∈ separableClosure k (Z.residueField (genericPoint Z)) :=
    mem_separableClosure_iff.2 (PerfectField.separable_of_irreducible (minpoly.irreducible hφa.isIntegral))
  have hs' := hsep ▸ hs
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hs'
  exact ⟨c, hinj ((φ.commutes c).trans hc)⟩

end KLOS.Lsim.Dense.CiX

end
