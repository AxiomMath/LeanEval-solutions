module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadHomMain
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

set_option maxSynthPendingDepth 3

/-!
# (S3 core) points of a scheme over `R` are determined after the faithfully flat base change
`R → R ⊗_K L` (`K ⊆ L` fields)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent

theorem epi_specMap_tensor (K R L : Type u) [Field K] [Field L] [Algebra K L] [CommRing R]
    [Algebra K R] :
    Epi (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[K] L))) := by
  haveI : Module.FaithfullyFlat K L := inferInstance
  haveI : Module.FaithfullyFlat R (R ⊗[K] L) :=
    Module.FaithfullyFlat.instTensorProduct K L R
  have h : (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[K] L).FaithfullyFlat := by
    exact (RingHom.faithfullyFlat_algebraMap_iff (R := R) (S := R ⊗[K] L)).2 inferInstance
  obtain ⟨h1, h2⟩ := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[K] L))).2 h
  exact Flat.epi_of_flat_of_surjective _

theorem ptsMap_tensor_injective (K R L : Type u) [Field K] [Field L] [Algebra K L] [CommRing R]
    [Algebra K R] {A : Type u} [CommRing A] (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (ψ : A →+* R) :
    Function.Injective (PtsAt.map J (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[K] L)
      (rfl : _ = (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[K] L).comp ψ)) := by
  haveI := epi_specMap_tensor K R L
  intro x y hxy
  apply Over.OverMorphism.ext
  have := congrArg (fun z => z.left) hxy
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom,
    Over.homMk_left] at this
  exact (cancel_epi _).mp this

end KLOS.Descent

end
