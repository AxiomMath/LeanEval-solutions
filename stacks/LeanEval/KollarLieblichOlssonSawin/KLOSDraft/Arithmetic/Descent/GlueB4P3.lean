module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P2

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P3: spreading out an invertible sheaf (Čech datum)

Interface (pinned):
* `PicCocycle Y V` — a Čech `1`-cocycle of units for the open family `V` of `Y`.
* `PicCocycle.pullbackTo` — pullback of a cocycle along `g : Y' ⟶ Y` to the family `W i = g⁻¹ V i`.
* (moved to `GlueB4P3d`: `PicCocycle.cls`, `cls_pullbackTo`; to `GlueB4P3z`: `exists_cocycle_of_vanishing`
  (**P3b**) and `exists_stage_pic`.)
* `exists_spread_cocycle` (**P3c**) — a cocycle over `K` spreads to a larger stage.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Stacks.SheafOfModules

universe u

namespace KLOS.Descent.Glue

section Cocycle

variable {Y : Scheme.{u}} {ι : Type u} {V : ι → Y.Opens}

/-- the restriction `Γ(Y, V i ⊓ V j) ⟶ Γ(Y, V i ⊓ V j ⊓ V l)` -/
abbrev resIJ (V : ι → Y.Opens) (i j l : ι) :
    Γ(Y, V i ⊓ V j) →+* Γ(Y, V i ⊓ V j ⊓ V l) :=
  (Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ⊓ V l ≤ V i ⊓ V j)).op).hom

/-- Restriction of sections `Γ(Y, V i ⊓ V j) →+* Γ(Y, V i ⊓ V j ⊓ V l)` to the triple overlap. -/
abbrev resJL (V : ι → Y.Opens) (i j l : ι) :
    Γ(Y, V j ⊓ V l) →+* Γ(Y, V i ⊓ V j ⊓ V l) :=
  (Y.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
    V i ⊓ V j ⊓ V l ≤ V j ⊓ V l)).op).hom

/-- Restriction of sections `Γ(Y, V j ⊓ V l) →+* Γ(Y, V i ⊓ V j ⊓ V l)` to the triple overlap. -/
abbrev resIL (V : ι → Y.Opens) (i j l : ι) :
    Γ(Y, V i ⊓ V l) →+* Γ(Y, V i ⊓ V j ⊓ V l) :=
  (Y.presheaf.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
    V i ⊓ V j ⊓ V l ≤ V i ⊓ V l)).op).hom

variable (V) in
/-- A Čech `1`-cocycle of units: `u i j ∈ Γ(V i ⊓ V j)ˣ` with `u i j · u j l = u i l` on the triple
overlaps (this forces `u i i = 1` and `u j i = (u i j)⁻¹`). -/
structure PicCocycle where
  u : ∀ i j, (Γ(Y, V i ⊓ V j))ˣ
  cocycle : ∀ i j l, resIJ V i j l (u i j) * resJL V i j l (u j l) = resIL V i j l (u i l)

/-- naturality of `g.app` for restricted sections -/
lemma pb_res {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) {A B : Y.Opens} (hBA : B ≤ A) {Z Z' : Y'.Opens}
    (hZ : Z ≤ g ⁻¹ᵁ A) (hZ' : Z' ≤ Z) (hZ'B : Z' ≤ g ⁻¹ᵁ B) (r : Γ(Y, A)) :
    (Y'.presheaf.map (homOfLE hZ').op).hom ((Y'.presheaf.map (homOfLE hZ).op).hom
      ((g.app A).hom r)) =
    (Y'.presheaf.map (homOfLE hZ'B).op).hom ((g.app B).hom
      ((Y.presheaf.map (homOfLE hBA).op).hom r)) := by
  have h := g.naturality (homOfLE hBA).op
  have h1 := congr($h r)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
  rw [h1]
  have e2 : Y'.presheaf.map (homOfLE hZ).op ≫ Y'.presheaf.map (homOfLE hZ').op =
      Y'.presheaf.map ((Opens.map g.base).map (homOfLE hBA)).op ≫
        Y'.presheaf.map (homOfLE hZ'B).op := by
    rw [← Functor.map_comp, ← Functor.map_comp]; rfl
  exact congr(CommRingCat.Hom.hom $e2 ((g.app A).hom r))

/-- Pullback of a cocycle along `g : Y' ⟶ Y`, for the family `W i = g⁻¹ V i`. -/
def PicCocycle.pullbackTo (c : PicCocycle V) {Y' : Scheme.{u}} (g : Y' ⟶ Y) (W : ι → Y'.Opens)
    (hW : ∀ i, W i = g ⁻¹ᵁ V i) : PicCocycle W where
  u i j := Units.map
    ((Y'.presheaf.map (homOfLE (by rw [hW i, hW j]; exact le_rfl :
        W i ⊓ W j ≤ g ⁻¹ᵁ (V i ⊓ V j))).op).hom.comp (g.app (V i ⊓ V j)).hom : _ →* _) (c.u i j)
  cocycle i j l := by
    obtain rfl : W = fun i => g ⁻¹ᵁ V i := funext hW
    simp only [Units.coe_map, MonoidHom.coe_comp, Function.comp_apply]
    have hT : (g ⁻¹ᵁ V i ⊓ g ⁻¹ᵁ V j ⊓ g ⁻¹ᵁ V l) ≤ g ⁻¹ᵁ (V i ⊓ V j ⊓ V l) := le_rfl
    have p1 := pb_res g (inf_le_left : V i ⊓ V j ⊓ V l ≤ V i ⊓ V j) (le_rfl :
      g ⁻¹ᵁ V i ⊓ g ⁻¹ᵁ V j ≤ g ⁻¹ᵁ (V i ⊓ V j)) (inf_le_left : g ⁻¹ᵁ V i ⊓ g ⁻¹ᵁ V j ⊓
      g ⁻¹ᵁ V l ≤ _) hT (c.u i j : Γ(Y, V i ⊓ V j))
    have p2 := pb_res g (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
      V i ⊓ V j ⊓ V l ≤ V j ⊓ V l) (le_rfl : g ⁻¹ᵁ V j ⊓ g ⁻¹ᵁ V l ≤ g ⁻¹ᵁ (V j ⊓ V l))
      (le_inf (inf_le_left.trans inf_le_right) inf_le_right : g ⁻¹ᵁ V i ⊓ g ⁻¹ᵁ V j ⊓
      g ⁻¹ᵁ V l ≤ _) hT (c.u j l : Γ(Y, V j ⊓ V l))
    have p3 := pb_res g (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      V i ⊓ V j ⊓ V l ≤ V i ⊓ V l) (le_rfl : g ⁻¹ᵁ V i ⊓ g ⁻¹ᵁ V l ≤ g ⁻¹ᵁ (V i ⊓ V l))
      (le_inf (inf_le_left.trans inf_le_left) inf_le_right : g ⁻¹ᵁ V i ⊓ g ⁻¹ᵁ V j ⊓
      g ⁻¹ᵁ V l ≤ _) hT (c.u i l : Γ(Y, V i ⊓ V l))
    have h := congrArg (fun z => (Y'.presheaf.map (homOfLE hT).op).hom ((g.app _).hom z))
      (c.cocycle i j l)
    simp only [map_mul] at h
    refine (congrArg₂ (· * ·) p1 p2).trans (h.trans p3.symm)

end Cocycle


end KLOS.Descent.Glue

end
