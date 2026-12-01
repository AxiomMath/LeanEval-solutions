module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P3dGlue

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P3d: the Picard class of a cocycle and its naturality
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Stacks.SheafOfModules

universe u

namespace KLOS.Descent.Glue

section Leaves

variable {Y : Scheme.{u}} {ι : Type u} {V : ι → Y.Opens}

/-- The module glued from the trivial charts `𝒪_{V i}` along the units `c.u i j`. -/
def PicCocycle.glued (c : PicCocycle V) : Y.Modules := c.glueData.glued

/-- The glued module is trivialised along `c`. -/
def PicCocycle.gluedTriv (c : PicCocycle V) : CocycleTriv c c.glued := c.gluedTriv'

/-- The glued module is invertible when the `V i` cover. -/
theorem PicCocycle.isInvertible_glued (c : PicCocycle V) (hV : (⨆ i, V i) = ⊤) :
    Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf c.glued :=
  c.isInvertible_glued' hV

/-- **P3d (gluing, definition).**  The Picard class of the invertible sheaf glued from the trivial
charts `𝒪_{V i}` by the cocycle `c`. -/
def PicCocycle.cls (c : PicCocycle V) (hV : (⨆ i, V i) = ⊤) : Y.picardGroup :=
  Y.picardClass c.glued (c.isInvertible_glued hV)

/-- Any invertible module trivialised along `c` has class `c.cls`. -/
theorem PicCocycle.cls_eq_picardClass (c : PicCocycle V) (hV : (⨆ i, V i) = ⊤) {N : Y.Modules}
    (T : CocycleTriv c N) (hN : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf N) :
    c.cls hV = Y.picardClass N hN :=
  (Y.picardClass_eq_iff _ _ _ _).2 ⟨c.gluedTriv.iso T hV⟩

/-- **P3d (naturality).**  `cls` commutes with pullback. -/
theorem PicCocycle.cls_pullbackTo (c : PicCocycle V) (hV : (⨆ i, V i) = ⊤) {Y' : Scheme.{u}}
    (g : Y' ⟶ Y) (W : ι → Y'.Opens) (hW : ∀ i, W i = g ⁻¹ᵁ V i) (hW' : (⨆ i, W i) = ⊤) :
    pullbackPicardHom g (c.cls hV) = (c.pullbackTo g W hW).cls hW' := by
  obtain rfl : W = fun i => g ⁻¹ᵁ V i := funext hW
  have hinv := c.isInvertible_glued hV
  unfold PicCocycle.cls
  rw [pullbackPicardHom_picardClass g c.glued hinv]
  refine ((Y'.picardClass_eq_iff _ _ _ _).2 ?_).symm
  refine ⟨(CocycleTriv.pullback_iso g c c.gluedTriv (c.pullbackTo g _ (fun _ => rfl)).gluedTriv hV hW').some.symm⟩

end Leaves

end KLOS.Descent.Glue

end
