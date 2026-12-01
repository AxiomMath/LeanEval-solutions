module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3d
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Descent

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P3b: extracting a Čech cocycle from a locally trivial Picard class
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Stacks.SheafOfModules
open Stacks.SheafOfModules.TensorStalkRingedSpace

universe u

namespace KLOS.Descent.Glue

variable {Y : Scheme.{u}}

/-- Stage A: a Picard class dying on an open `T` is trivialised there by a section. -/
theorem exists_trivialising_section (L : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hL : IsInvertible Y.presheaf Y.ringCatIsSheaf L) (T : Y.Opens)
    (h : pullbackPicardHom T.ι (Y.picardClass L hL) = 0) :
    ∃ a : L.val.obj (op T), ∀ (V : Y.Opens) (hV : V ≤ T),
      Function.Bijective fun c : Y.toRingedSpace.presheaf.obj (op V) =>
        c • (L.val.map (homOfLE hV).op a) := by
  have h1 := pullbackPicardHom_picardClass T.ι L hL
  have h2 := (pullbackPicardClass_eq_zero_iff T.ι L hL).1 (h1.symm.trans h)
  obtain ⟨φ⟩ := h2
  exact exists_bijective_smul_of_over_iso_unit (X := Y.toRingedSpace) L T
    (Stacks.Modules.overIsoUnitOfRestrictIsoUnit L T
      ((Scheme.Modules.restrictFunctorIsoPullback T.ι).app L ≪≫ φ))

section Cocycle

variable {ι : Type u} {V : ι → Y.Opens}

/-- Stage B: trivialising sections on every `V i` determine a cocycle of transition units, with the
convention `a i = u i j • a j` on `V i ⊓ V j`. -/
theorem exists_cocycle_of_sections (L : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (a : ∀ i, L.val.obj (op (V i)))
    (ha : ∀ i (W : Y.Opens) (hW : W ≤ V i),
      Function.Bijective fun c : Y.toRingedSpace.presheaf.obj (op W) =>
        c • (L.val.map (homOfLE hW).op (a i))) :
    ∃ c : PicCocycle V, ∀ i j,
      (c.u i j : Γ(Y, V i ⊓ V j)) •
          (L.val.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (a j))
        = L.val.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (a i) := by
  choose u hu using fun i j => Stacks.SheafOfModules.exists_units_smul_eq (X := Y.toRingedSpace) L
    (V i ⊓ V j) (L.val.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (a j))
    (L.val.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (a i))
    (ha j _ inf_le_right) (ha i _ inf_le_left)
  refine ⟨⟨u, fun i j l => ?_⟩, hu⟩
  set T := V i ⊓ V j ⊓ V l with hT
  have hTi : T ≤ V i := inf_le_left.trans inf_le_left
  have hTj : T ≤ V j := inf_le_left.trans inf_le_right
  have hTl : T ≤ V l := inf_le_right
  have key : ∀ (P : Y.Opens) (hP : T ≤ P) (m : Y.Opens) (hm : P ≤ m) (x : L.val.obj (op m)),
      L.val.map (homOfLE hP).op (L.val.map (homOfLE hm).op x)
        = L.val.map (homOfLE (hP.trans hm)).op x := fun P hP m hm x =>
    Stacks.SheafOfModules.map_restrict_comp (X := Y.toRingedSpace) L hP hm x
  have h1 : resIJ V i j l (u i j) • L.val.map (homOfLE hTj).op (a j)
      = L.val.map (homOfLE hTi).op (a i) := by
    have := congrArg (L.val.map (homOfLE (inf_le_left : T ≤ V i ⊓ V j)).op) (hu i j)
    erw [Stacks.SheafOfModules.map_smul_restrict (X := Y.toRingedSpace) L, key, key] at this
    exact this
  have h2 : resJL V i j l (u j l) • L.val.map (homOfLE hTl).op (a l)
      = L.val.map (homOfLE hTj).op (a j) := by
    have := congrArg (L.val.map (homOfLE (le_inf hTj hTl : T ≤ V j ⊓ V l)).op) (hu j l)
    erw [Stacks.SheafOfModules.map_smul_restrict (X := Y.toRingedSpace) L, key, key] at this
    exact this
  have h3 : resIL V i j l (u i l) • L.val.map (homOfLE hTl).op (a l)
      = L.val.map (homOfLE hTi).op (a i) := by
    have := congrArg (L.val.map (homOfLE (le_inf hTi hTl : T ≤ V i ⊓ V l)).op) (hu i l)
    erw [Stacks.SheafOfModules.map_smul_restrict (X := Y.toRingedSpace) L, key, key] at this
    exact this
  refine (ha l T hTl).1 ?_
  simp only
  rw [mul_smul]
  have h2' := congrArg (fun x => resIJ V i j l (u i j) • x) h2
  exact h2'.trans (h1.trans h3.symm)

end Cocycle

section Glue

variable {ι : Type u} {V : ι → Y.Opens}

/-- Stage C: the data of stages A and B make `L` a module trivialised along `c`. -/
theorem picardClass_eq_cls (hV : (⨆ i, V i) = ⊤)
    (L : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hL : IsInvertible Y.presheaf Y.ringCatIsSheaf L) (c : PicCocycle V)
    (a : ∀ i, L.val.obj (op (V i)))
    (ha : ∀ i (W : Y.Opens) (hW : W ≤ V i),
      Function.Bijective fun c : Y.toRingedSpace.presheaf.obj (op W) =>
        c • (L.val.map (homOfLE hW).op (a i)))
    (hc : ∀ i j,
      (c.u i j : Γ(Y, V i ⊓ V j)) •
          (L.val.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (a j))
        = L.val.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (a i)) :
    c.cls hV = Y.picardClass L hL :=
  c.cls_eq_picardClass hV ⟨a, ha, fun i j => (hc i j).symm⟩ hL

/-- **P3b (extraction).** -/
theorem exists_cocycle_of_vanishing (hV : (⨆ i, V i) = ⊤) (𝓛 : Y.picardGroup)
    (h : ∀ i, pullbackPicardHom (V i).ι 𝓛 = 0) : ∃ c : PicCocycle V, c.cls hV = 𝓛 := by
  obtain ⟨L, hL, rfl⟩ := exists_picardClass_eq Y.presheaf Y.ringCatIsSheaf 𝓛
  choose a ha using fun i => exists_trivialising_section L hL (V i) (h i)
  obtain ⟨c, hc⟩ := exists_cocycle_of_sections L a ha
  exact ⟨c, picardClass_eq_cls hV L hL c a ha hc⟩

end Glue

end KLOS.Descent.Glue

end
