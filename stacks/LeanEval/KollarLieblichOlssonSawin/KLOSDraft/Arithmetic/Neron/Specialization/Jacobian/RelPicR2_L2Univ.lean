module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJ
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJGeneric

set_option maxSynthPendingDepth 3

/-!
# L2 (generic Poincaré bundle): the universal line bundle on `C_R ×_R W` (EXTERNAL sub-lemma)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.R2.L2.Gen

section Universal

variable {F : Type u} [Field F] {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of F))
  {R : Type u} [CommRing R] (ρ : F →+* R) {L : Type u} [Field L] (β : R →+* L)
  {W : Scheme.{u}} (wR : W ⟶ Spec (CommRingCat.of R))

/-- `C_L ⟶ C_R ×_R W` attached to a point `x : Spec L → W` over `β`. -/
def qx (x : Spec (CommRingCat.of L) ⟶ W) (hx : x ≫ wR = Spec.map (CommRingCat.ofHom β)) :
    extCurve f (β.comp ρ) ⟶
      pullback (pullback.snd f (Spec.map (CommRingCat.ofHom ρ))) wR :=
  pullback.lift
    (pullback.map f (Spec.map (CommRingCat.ofHom (β.comp ρ))) f (Spec.map (CommRingCat.ofHom ρ))
      (𝟙 C) (Spec.map (CommRingCat.ofHom β)) (𝟙 _) (by simp)
      (by rw [Category.comp_id, ← Spec.map_comp]; rfl))
    (extCurveπ f (β.comp ρ) ≫ x) (by
      rw [Category.assoc, hx]
      exact pullback.lift_snd _ _ _)

/-- The `L`-point `x ≫ m` of `J` over `β ∘ ρ`. -/
def ptOf {J : Over (Spec (CommRingCat.of F))} [GrpObj J] (m : W ⟶ J.left)
    (hm : m ≫ J.hom = wR ≫ Spec.map (CommRingCat.ofHom ρ))
    (x : Spec (CommRingCat.of L) ⟶ W) (hx : x ≫ wR = Spec.map (CommRingCat.ofHom β)) :
    PtsAt J (β.comp ρ) :=
  Over.homMk (x ≫ m) (by
    simp only [Over.mk_hom]
    rw [Category.assoc, hm, ← Category.assoc, hx, ← Spec.map_comp]
    rfl)


@[reassoc]
theorem qx_snd (x : Spec (CommRingCat.of L) ⟶ W) (hx : x ≫ wR = Spec.map (CommRingCat.ofHom β)) :
    qx f ρ β wR x hx ≫ pullback.snd _ _ = extCurveπ f (β.comp ρ) ≫ x :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem qx_fst_fst (x : Spec (CommRingCat.of L) ⟶ W) (hx : x ≫ wR = Spec.map (CommRingCat.ofHom β)) :
    qx f ρ β wR x hx ≫ pullback.fst _ _ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ρ)) =
      extCurveι f (β.comp ρ) := by
  unfold qx
  rw [← Category.assoc, pullback.lift_fst]
  unfold pullback.map
  rw [pullback.lift_fst, Category.comp_id]

@[reassoc]
theorem qx_fst_snd (x : Spec (CommRingCat.of L) ⟶ W) (hx : x ≫ wR = Spec.map (CommRingCat.ofHom β)) :
    qx f ρ β wR x hx ≫ pullback.fst _ _ ≫ pullback.snd f (Spec.map (CommRingCat.ofHom ρ)) =
      extCurveπ f (β.comp ρ) ≫ Spec.map (CommRingCat.ofHom β) := by
  unfold qx
  rw [← Category.assoc, pullback.lift_fst]
  unfold pullback.map
  rw [pullback.lift_snd]

end Universal

end KLOS.Neron.Spec.R2.L2.Gen

end
