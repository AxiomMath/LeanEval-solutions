module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.PicU
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Projective.RegularProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeProjection

set_option maxSynthPendingDepth 3

/-!
# `Pic ℙᵐ_k → Pic V` is surjective for an open `V ⊆ ℙᵐ_k`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji

variable {k : Type u} [Field k] {m : ℕ}

theorem surjective_pullbackPicardHom_Pn_ι (V : (Pn k m).Opens) :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom V.ι) := by
  haveI : IsLocallyNoetherian (Pn k m) :=
    Stacks.AlgebraicGeometry.Proj.isLocallyNoetherian_proj _
  intro y
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq
    V.toScheme.presheaf V.toScheme.ringCatIsSheaf y
  have : AlgebraicGeometry.SheafOfModules.IsInvertible V.toScheme.sheaf.obj
      V.toScheme.ringCatSheaf.property L := hL
  obtain ⟨L', hL', ⟨e⟩⟩ :=
    AlgebraicGeometry.exists_isInvertible_pullback_iso_of_isLocallyNoetherian
      V L fun x _ =>
        haveI := Stacks.AlgebraicGeometry.ProjPolyChart.isRegularLocalRing_stalk_proj k m x
        IsRegularLocalRing.uniqueFactorizationMonoid _
  have hL'' : Stacks.SheafOfModules.IsInvertible (Pn k m).presheaf (Pn k m).ringCatIsSheaf L' :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hL'
  refine ⟨(Pn k m).picardClass L' hL'', ?_⟩
  exact (Stacks.SheafOfModules.pullbackPicardHom_picardClass V.ι L' hL'').trans
    ((Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨e.symm⟩)

/-- Restriction of line bundles along any open immersion into `ℙᵐ` is surjective. -/
theorem surjective_pullbackPicardHom_Pn {V : Scheme.{u}} (j : V ⟶ Pn k m) [IsOpenImmersion j] :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom j) := by
  intro x
  let W : (Pn k m).Opens := j.opensRange
  let e : V ≅ W.toScheme := j.isoOpensRange
  have he : e.hom ≫ W.ι = j := j.isoOpensRange_hom_ι
  obtain ⟨w, hw⟩ := surjective_pullbackPicardHom_Pn_ι W
    (Stacks.SheafOfModules.pullbackPicardHom e.inv x)
  refine ⟨w, ?_⟩
  rw [← he, Stacks.SheafOfModules.pullbackPicardHom_comp_apply, hw,
    ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply, e.hom_inv_id,
    Stacks.SheafOfModules.pullbackPicardHom_id]
  rfl

end KLOS.Ji

end
