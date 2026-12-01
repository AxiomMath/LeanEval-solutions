module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.FamilyPB
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.UpperSemicontinuity
public import Mathlib.AlgebraicGeometry.Pullbacks

set_option maxSynthPendingDepth 3

/-!
# Homeomorphism invariance of dimension and fibres
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace KLOS.Family

/-- Irreducible components and their dimensions are transported by homeomorphisms. -/
theorem exists_mem_irreducibleComponents_image {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (Z : Set B) (hZ : Z ∈ irreducibleComponents B) :
    e.symm '' Z ∈ irreducibleComponents A ∧
      topologicalKrullDim (e.symm '' Z) = topologicalKrullDim Z := by
  refine ⟨?_, (e.symm.image Z).isHomeomorph.topologicalKrullDim_eq.symm⟩
  have hZ' : Maximal IsIrreducible Z := hZ
  show Maximal IsIrreducible (e.symm '' Z)
  refine ⟨hZ'.1.image _ e.symm.continuous.continuousOn, fun s hs hle => ?_⟩
  have h1 : Z ⊆ e '' s := by
    intro z hz
    exact ⟨e.symm z, hle (Set.mem_image_of_mem e.symm hz), by simp⟩
  have h2 : e '' s ⊆ Z := hZ'.2 (hs.image _ e.continuous.continuousOn) h1
  intro a ha
  exact ⟨e a, h2 (Set.mem_image_of_mem e ha), by simp⟩

/-- The dimension of `P` is the dimension of the fibre if `P` is a pullback of `π` along the
residue field point. -/
theorem topologicalKrullDim_eq_fiberDimension {T P B : Scheme.{u}} (u : P ⟶ B) (π : B ⟶ T) (t : T)
    (σ : P ⟶ Spec (T.residueField t)) (hpb : IsPullback u σ π (T.fromSpecResidueField t)) :
    topologicalKrullDim P = Scheme.Hom.fiberDimension π t := by
  exact hpb.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq

theorem fiberDimension_iso_comp {T B' B : Scheme.{u}} (α : B' ≅ B) (π : B ⟶ T) (t : T) :
    Scheme.Hom.fiberDimension (α.hom ≫ π) t = Scheme.Hom.fiberDimension π t := by
  let m := pullback.map (α.hom ≫ π) (T.fromSpecResidueField t) π (T.fromSpecResidueField t)
    α.hom (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : IsIso m := inferInstance
  exact (Scheme.Hom.homeomorph m).isHomeomorph.topologicalKrullDim_eq

end KLOS.Family

end
