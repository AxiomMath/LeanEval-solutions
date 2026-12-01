module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeAbelian

set_option maxSynthPendingDepth 3

/-!
# An abelian variety over a field is an abelian scheme over `Spec` of the field
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.Descent

theorem isAbelianScheme_of_isAbelianVariety (k : Type u) [Field k]
    (A : Over (Spec (CommRingCat.of k))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety k A] :
    IsAbelianScheme A := by
  haveI : IsProperVariety k A.hom := inferInstance
  haveI : IsProper A.hom := inferInstance
  haveI : LocallyOfFinitePresentation A.hom := inferInstance
  haveI : Flat A.hom := inferInstance
  refine { fibre_isAbelianVariety := fun x => ?_ }
  let ψ := Spec.preimage ((Spec (CommRingCat.of k)).fromSpecResidueField x)
  letI : Algebra k ((Spec (CommRingCat.of k)).residueField x) := ψ.hom.toAlgebra
  have h := AlgebraicGeometry.isAbelianVariety_pullbackObj (k := k)
    (K := (Spec (CommRingCat.of k)).residueField x) A
  have hx : (Spec (CommRingCat.of k)).fromSpecResidueField x =
      Spec.map (CommRingCat.ofHom (algebraMap k ((Spec (CommRingCat.of k)).residueField x))) :=
    (Spec.map_preimage _).symm
  rw [hx]
  exact h

end KLOS.Descent

end
