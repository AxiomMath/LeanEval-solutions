module

public import StacksFrontier.AlgebraicGeometry.PicardGroup.Descent
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import StacksFrontier.AlgebraicGeometry.PicardGroup.Pullback

set_option maxSynthPendingDepth 3

/-!
# Gluing triviality of a line bundle over a finite disjoint open cover
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.G.R2.Export

/-- A class trivial on an open `V` is trivialised there by a section. -/
theorem exists_trivializing_of_pullback_zero {X : Scheme.{u}}
    (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hL : IsInvertible X.presheaf X.ringCatIsSheaf L) (V : X.Opens)
    (h : pullbackPicardHom V.ι (X.picardClass L hL) = 0) :
    ∃ a : L.val.obj (op V), ∀ (V' : X.Opens) (hV' : V' ≤ V),
        Function.Bijective fun c : X.toRingedSpace.presheaf.obj (op V') =>
          c • (L.val.map (homOfLE hV').op a) := by
  have h2 := pullbackPicardHom_picardClass V.ι L hL
  have h' : pullbackPicardClass V.ι L hL = 0 := h2.symm.trans h
  have h1 := (pullbackPicardClass_eq_zero_iff V.ι L hL).1 h'
  obtain ⟨e⟩ := h1
  exact exists_bijective_smul_of_over_iso_unit (X := X.toRingedSpace) L V
    (Stacks.Modules.overIsoUnitOfRestrictIsoUnit L V
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app L ≪≫ e))

theorem subsingleton_obj_bot {X : RingedSpace.{u, u}}
    (L : SheafOfModules.{u} (structureSheafRing X)) (U : Opens X.carrier) (hU : U = ⊥) :
    Subsingleton (L.val.presheaf.obj (op U)) := by
  subst hU
  let F : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨L.val.presheaf, SheafOfModules.isSheaf L⟩
  have hT := F.isTerminalOfEmpty
  have hz : Limits.IsZero (F.obj.obj (op ⊥)) :=
    Limits.IsZero.of_iso (Limits.isZero_zero AddCommGrpCat)
      (hT.uniqueUpToIso (Limits.isZero_zero AddCommGrpCat).isTerminal)
  exact AddCommGrpCat.subsingleton_of_isZero hz

/-- Gluing a family of sections on pairwise disjoint opens. -/
theorem exists_section_of_disjoint {X : RingedSpace.{u, u}}
    (L : SheafOfModules.{u} (structureSheafRing X)) {ι : Type*}
    (V : ι → Opens X.carrier) (hdisj : Pairwise fun i j => Disjoint (V i) (V j))
    (hcover : ⨆ i, V i = ⊤) (a : ∀ i, L.val.obj (op (V i))) :
    ∃ s : L.val.sections, ∀ i, s.eval (op (V i)) = a i := by
  classical
  let F : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨L.val.presheaf, SheafOfModules.isSheaf L⟩
  have hc : TopCat.Presheaf.IsCompatible L.val.presheaf V a := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · haveI := subsingleton_obj_bot L (V i ⊓ V j) (disjoint_iff.1 (hdisj hij))
      exact Subsingleton.elim _ _
  obtain ⟨g₀, hg, -⟩ := F.existsUnique_gluing' V ⊤ (fun _ => homOfLE le_top) hcover.ge a hc
  let g : L.val.obj (op ⊤) := g₀
  have hg' : ∀ i, L.val.map (homOfLE (le_top (a := V i))).op g = a i := hg
  refine ⟨PresheafOfModules.sectionsMk
    (fun A => L.val.map (homOfLE (le_top (a := A.unop))).op g) ?_, hg'⟩
  intro A B f
  rw [← L.val.map_comp_apply]
  exact L.val.congr_map_apply (Subsingleton.elim _ _) g

/-- A line bundle trivial on each member of a finite-or-not disjoint open cover is trivial. -/
theorem pic_eq_zero_of_disjoint_cover {X : Scheme.{u}} {ι : Type*} (V : ι → X.Opens)
    (hdisj : Pairwise fun i j => Disjoint (V i) (V j)) (hcover : ⨆ i, V i = ⊤)
    (N : X.picardGroup) (h : ∀ i, pullbackPicardHom (V i).ι N = 0) : N = 0 := by
  obtain ⟨L, hL, rfl⟩ := exists_picardClass_eq X.presheaf X.ringCatIsSheaf N
  choose a ha using fun i => exists_trivializing_of_pullback_zero L hL (V i) (h i)
  obtain ⟨s, hs⟩ := exists_section_of_disjoint (X := X.toRingedSpace) L V hdisj hcover a
  have hiso := nonempty_iso_unit_of_bijective_smul_on_cover (X := X.toRingedSpace) L s V
    hcover (fun i V' hV' => by
      have hev : s.eval (op V') = L.val.map (homOfLE hV').op (s.eval (op (V i))) :=
        (PresheafOfModules.sections_property s (homOfLE hV').op).symm
      rw [hev, hs i]
      exact ha i V' hV')
  exact (picardClass_eq_zero_iff X.presheaf X.ringCatIsSheaf L hL).2 hiso

end KLOS.Neron.Spec.G.R2.Export

end
