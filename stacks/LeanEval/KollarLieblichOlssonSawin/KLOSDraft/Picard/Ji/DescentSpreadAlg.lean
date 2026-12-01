module

public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.FunctionField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup

set_option maxSynthPendingDepth 3

/-!
# Vendored from `KLOSDraft/Linkage/Link/ResidueProofs/Over/XresBasic.lean`

`algClosed_of_geometricallyIrreducible` (same proof), copied here to avoid the import cycle
`Link.XresBasic → … → Similarity.Detect → Picard.Lefschetz → Ji.DescentNTD → Ji.DescentSpreadA3`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits KLOS.LeanEvalDefs

namespace KLOS.Ji
universe u

/-- In characteristic zero, a geometrically irreducible integral scheme over `k` has `k`
algebraically closed in its function field (converse of
`Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar`; Stacks 054Q). -/
theorem algClosed_of_geometricallyIrreducible' {Y : Scheme.{u}} {K : Type u} [Field K] [CharZero K]
    (g : Y ⟶ Spec (.of K)) [IrreducibleSpace Y] [IsIntegral Y] [GeometricallyIrreducible g] :
    letI := functionFieldAlgebra g
    ∀ a : Y.functionField, IsAlgebraic K a → a ∈ Set.range (algebraMap K Y.functionField) := by
  letI := functionFieldAlgebra g
  intro a ha
  have hξ : IsGenericPoint (genericPoint Y) Set.univ := genericPoint_spec Y
  have tfae := geometricallyIrreducible_tfae_functionField K Y g (genericPoint Y) hξ
  letI : Algebra K (Y.residueField (genericPoint Y)) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop ≫ Y.Γevaluation (genericPoint Y)).hom.toAlgebra
  have hbot := (tfae.out 1 3).1 ‹_›
  let φ : Y.functionField →ₐ[K] Y.residueField (genericPoint Y) :=
    { (Y.residue (genericPoint Y)).hom with
      commutes' := fun c => by
        show (Y.residue (genericPoint Y)).hom
            ((Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom
              (g.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c))) = _
        rfl }
  have hinj : Function.Injective φ := (Y.residue (genericPoint Y)).hom.injective
  have hmem : φ a ∈ separableClosure K (Y.residueField (genericPoint Y)) := by
    rw [mem_separableClosure_iff]
    exact (minpoly.irreducible ((isAlgebraic_iff_isIntegral.mp ((isAlgebraic_algHom_iff φ hinj).mpr ha)))).separable
  rw [hbot] at hmem
  obtain ⟨c, hc⟩ := (IntermediateField.mem_bot).1 hmem
  refine ⟨c, hinj ?_⟩
  rw [φ.commutes]; exact hc


end KLOS.Ji

end
