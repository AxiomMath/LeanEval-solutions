module

public import StacksFrontier.AlgebraicGeometry.PicardGroup.Descent
public import StacksFrontier.AlgebraicGeometry.SectionRingGeometric.GlobalSections

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P3a: gluing local trivialising sections
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Stacks.SheafOfModules

universe u

namespace KLOS.Descent.Glue

variable {X : RingedSpace.{u, u}} (L : SheafOfModules.{u} (structureSheafRing X))

/-- A global section by which multiplication is bijective on a basis of opens trivialises `L`. -/
theorem nonempty_iso_unit_of_bijective_smul_on_basis (s : L.val.sections)
    (S : Set (Opens X.carrier)) (hS : Opens.IsBasis S)
    (hs : ∀ V ∈ S, Function.Bijective fun c : X.presheaf.obj (op V) => c • s.eval (op V)) :
    Nonempty (L ≅ SheafOfModules.unit (structureSheafRing X)) := by
  have h : IsIso (L.unitHomEquiv.symm s) := by
    refine isIso_of_isIso_val_app _ fun A => ?_
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ?_
    let F : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨L.val.presheaf, SheafOfModules.isSheaf L⟩
    let G : TopCat.Sheaf AddCommGrpCat X.carrier :=
      ⟨(SheafOfModules.unit (structureSheafRing X)).val.presheaf,
        SheafOfModules.isSheaf _⟩
    let ψ : G ⟶ F := ⟨(PresheafOfModules.toPresheaf _).map (L.unitHomEquiv.symm s).val⟩
    have hB : Opens.IsBasis (Set.range (Subtype.val : S → Opens X.carrier)) := by
      rwa [Subtype.range_coe]
    have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB
      (fun ⟨V, hV⟩ => (ConcreteCategory.isIso_iff_bijective _).mpr
        ((bijective_unitHomEquiv_symm_val_app_iff L s (op V)).2 (hs V hV)))
    exact (ConcreteCategory.isIso_iff_bijective
      (((TopCat.Sheaf.forget AddCommGrpCat X.carrier).map ψ).app A)).mp inferInstance
  exact ⟨(@asIso _ _ _ _ (L.unitHomEquiv.symm s) h).symm⟩

/-- Sections of a sheaf of modules glue. -/
theorem exists_section_glue {ι : Type*} (W : ι → Opens X.carrier) (hW : (⨆ i, W i) = ⊤)
    (t : ∀ i, L.val.obj (op (W i)))
    (hc : ∀ i j, L.val.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (t i) =
      L.val.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (t j)) :
    ∃ g : L.val.obj (op ⊤), ∀ i, L.val.map (homOfLE (le_top : W i ≤ ⊤)).op g = t i := by
  let F : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨L.val.presheaf, SheafOfModules.isSheaf L⟩
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' (F := F) W ⊤ (fun i => homOfLE le_top)
    hW.ge (fun i => (t i : F.obj.obj (op (W i)))) (fun i j => hc i j)
  exact ⟨g, hg⟩

/-- **Gluing local trivialising sections.**  Sections `t i` of a module `P` on a scheme `Z` over a
cover `W i`, agreeing on overlaps and such that multiplication by `t i` is bijective on every
affine open below `W i`, trivialise `P`. -/
theorem nonempty_iso_unit_of_local_sections {Z : Scheme.{u}} (P : SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) {ι : Type*}
    (W : ι → Z.Opens) (hW : (⨆ i, W i) = ⊤) (t : ∀ i, P.val.obj (op (W i)))
    (hc : ∀ i j, P.val.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op (t i) =
      P.val.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op (t j))
    (hbij : ∀ i (V : Z.Opens), IsAffineOpen V → ∀ h : V ≤ W i,
      Function.Bijective fun c : Γ(Z, V) => c • P.val.map (homOfLE h).op (t i)) :
    Nonempty (P ≅ SheafOfModules.unit (structureSheafRing Z.toRingedSpace)) := by
  obtain ⟨g, hg⟩ := exists_section_glue (X := Z.toRingedSpace) P W hW t hc
  let s : P.val.sections := (Stacks.SectionRingGeometric.sectionsEquivObj
    CategoryTheory.Limits.isTerminalTop P.val).symm g
  have hs : ∀ V : Z.Opens, s.eval (op V) = P.val.map (homOfLE (le_top : V ≤ ⊤)).op g := by
    intro V
    exact P.val.congr_map_apply (Subsingleton.elim _ _) g
  refine nonempty_iso_unit_of_bijective_smul_on_basis (X := Z.toRingedSpace) P s
    {V | IsAffineOpen V ∧ ∃ i, V ≤ W i} ?_ ?_
  · refine Opens.isBasis_iff_nbhd.2 fun {V x} hx => ?_
    have hxW : x ∈ ⨆ i, W i := by rw [hW]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hxW
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUle⟩ :=
      (Z.isBasis_affineOpens).exists_subset_of_mem_open (a := x) (show x ∈ V ⊓ W i from ⟨hx, hi⟩)
        (V ⊓ W i).isOpen
    exact ⟨U, ⟨hU, i, fun y hy => (hUle hy).2⟩, hxU, fun y hy => (hUle hy).1⟩
  · rintro V ⟨hV, i, hVi⟩
    have e : s.eval (op V) = P.val.map (homOfLE hVi).op (t i) := by
      rw [hs, ← hg i, ← PresheafOfModules.map_comp_apply]
      exact P.val.congr_map_apply (Subsingleton.elim _ _) g
    rw [e]
    exact hbij i V hV hVi

end KLOS.Descent.Glue

end
