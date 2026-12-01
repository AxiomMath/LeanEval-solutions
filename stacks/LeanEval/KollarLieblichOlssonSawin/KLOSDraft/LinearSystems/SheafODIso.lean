module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODInvertible
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor

set_option maxSynthPendingDepth 3

/-!
# A morphism out of a sheafification which is locally bijective on the presheaf level is an iso
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace KLOS

variable {X : Scheme.{u}}

open PresheafOfModules in
theorem isIso_sheafificationHomEquiv_symm
    (P : PresheafOfModules.{u} X.ringCatSheaf.obj) (F : X.Modules)
    (θ : P ⟶ (restrictScalars (𝟙 X.ringCatSheaf.obj)).obj ((SheafOfModules.forget _).obj F))
    [hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) ((toPresheaf _).map θ)]
    [hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) ((toPresheaf _).map θ)] :
    IsIso ((sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm θ) := by
  set φ := (sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm θ with hφ
  have hθ : (toPresheaf _).map θ = CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf ≫
      (toPresheaf _).map φ.val := by
    have := toPresheaf_map_sheafificationHomEquiv_def (𝟙 X.ringCatSheaf.obj) φ
    rwa [hφ, Equiv.apply_symm_apply] at this
  have hs : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) := inferInstance
  have h1 : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((toPresheaf _).map φ.val) :=
    @Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac _ _
      (Opens.grothendieckTopology X) _ _ _ _ _ _ _ _ _ _ _ ((toPresheaf _).map θ) hθ.symm hinj hs
  have h2 : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((toPresheaf _).map φ.val) :=
    @Presheaf.isLocallySurjective_of_isLocallySurjective_fac _ _
      (Opens.grothendieckTopology X) _ _ _ _ _ _ _ _ _ _ _ ((toPresheaf _).map θ) hθ.symm hsurj
  have h3 : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map φ) :=
    (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨h1, h2⟩
  exact isIso_of_reflects_iso φ (SheafOfModules.toSheaf X.ringCatSheaf)

theorem locallyBijective_of_local {P Q : TopCat.Presheaf Ab X} (f : P ⟶ Q)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∀ V : X.Opens, V ≤ U →
      Function.Bijective (f.app (op V))) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) f ∧
      Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) f := by
  constructor
  · refine ⟨fun {U'} a b hab => ?_⟩
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨U, hxU, hU⟩ := h x
    refine ⟨U ⊓ U'.unop, homOfLE inf_le_right, ?_, ⟨hxU, hx⟩⟩
    show P.map (homOfLE (inf_le_right : U ⊓ U'.unop ≤ U'.unop)).op a =
      P.map (homOfLE (inf_le_right : U ⊓ U'.unop ≤ U'.unop)).op b
    apply (hU (U ⊓ U'.unop) inf_le_left).1
    have e1 := NatTrans.naturality_apply f
      (homOfLE (inf_le_right : U ⊓ U'.unop ≤ U'.unop)).op a
    have e2 := NatTrans.naturality_apply f
      (homOfLE (inf_le_right : U ⊓ U'.unop ≤ U'.unop)).op b
    rw [e1, e2, hab]
  · refine ⟨fun {U'} t => ?_⟩
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨U, hxU, hU⟩ := h x
    obtain ⟨s, hs⟩ := (hU (U ⊓ U') inf_le_left).2 (Q.map (homOfLE (inf_le_right : U ⊓ U' ≤ U')).op t)
    exact ⟨U ⊓ U', homOfLE inf_le_right, ⟨s, hs⟩, ⟨hxU, hx⟩⟩

end KLOS

end
