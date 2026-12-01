module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYonedaAux1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FibreYoneda

set_option maxSynthPendingDepth 3

/-!
# Point calculus for base changes along ring maps (auxiliary for `E123SpreadPts`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent.E123

theorem ringHom_comp_comp_eq {X Y Z W : Type u} [CommRing X] [CommRing Y] [CommRing Z] [CommRing W]
    (a : X →+* Y) {ω : Y →+* Z} {ρ : Z →+* W} {ω' : Y →+* W} (h : ρ.comp ω = ω') :
    ρ.comp (ω.comp a) = ω'.comp a := by
  rw [← h, RingHom.comp_assoc]

section Pull

variable {L T R : Type u} [CommRing L] [CommRing T] [CommRing R] (a : L →+* T)
  {U V : Over (Spec (CommRingCat.of L))} [GrpObj U] [GrpObj V]

theorem pullProj_comp_map (u : U ⟶ V) (ω : T →+* R) {θ : L →+* R} (hθ : ω.comp a = θ)
    (z : PtsAt (BbcG a U) ω) :
    pullProj a V ω hθ (z ≫ (Over.pullback (Spec.map (CommRingCat.ofHom a))).map u) =
      pullProj a U ω hθ z ≫ u := by
  apply Over.OverMorphism.ext
  simp only [pullProj, Over.comp_left, Over.homMk_left, Category.assoc, Over.pullback_map_left, pullback.lift_fst]

theorem pullLift_comp (u : U ⟶ V) (ω : T →+* R) {θ : L →+* R} (hθ : ω.comp a = θ)
    (x : PtsAt U θ) :
    pullLift a V ω hθ (x ≫ u) =
      pullLift a U ω hθ x ≫ (Over.pullback (Spec.map (CommRingCat.ofHom a))).map u := by
  apply pullProj_injective a V ω hθ
  rw [pullProj_pullLift, pullProj_comp_map, pullProj_pullLift]

theorem pullProj_pullLift_cast (ω : T →+* R) {θ₁ θ₂ : L →+* R} (h₁ : ω.comp a = θ₁)
    (h₂ : ω.comp a = θ₂) (x : PtsAt U θ₁) :
    pullProj a U ω h₂ (pullLift a U ω h₁ x) =
      PtsAt.map U (RingHom.id R) (by rw [← h₁, ← h₂]; rfl) x := by
  subst h₁
  subst h₂
  rw [pullProj_pullLift, PtsAt.map_id]

end Pull


section Rel

variable {A₀ B K' T : Type u} [CommRing A₀] [CommRing B] [CommRing K'] [CommRing T]
  (ρ : A₀ →+* B) (κ : B →+* K') (κ0 : A₀ →+* K') (hκ : κ.comp ρ = κ0)
  (X₀ Y₀ : Over (Spec (CommRingCat.of A₀))) [GrpObj X₀] [GrpObj Y₀]

include hκ in
/-- Evaluating the generic-fibre morphism `f` and the stage morphism `g` related by
`α ≫ f = P g ≫ β` (with `α`, `β` compatible with the first projections) gives the same point. -/
theorem evalOmega_eq_of_rel
    (f : BbcG κ0 X₀ ⟶ BbcG κ0 Y₀) (g : BbcG ρ X₀ ⟶ BbcG ρ Y₀)
    (α : (Over.pullback (Spec.map (CommRingCat.ofHom κ))).obj (BbcG ρ X₀) ≅ BbcG κ0 X₀)
    (β : (Over.pullback (Spec.map (CommRingCat.ofHom κ))).obj (BbcG ρ Y₀) ≅ BbcG κ0 Y₀)
    (hα : α.hom.left ≫ pullback.fst X₀.hom (Spec.map (CommRingCat.ofHom κ0)) =
      pullback.fst (BbcG ρ X₀).hom (Spec.map (CommRingCat.ofHom κ)) ≫
        pullback.fst X₀.hom (Spec.map (CommRingCat.ofHom ρ)))
    (hβ : β.hom.left ≫ pullback.fst Y₀.hom (Spec.map (CommRingCat.ofHom κ0)) =
      pullback.fst (BbcG ρ Y₀).hom (Spec.map (CommRingCat.ofHom κ)) ≫
        pullback.fst Y₀.hom (Spec.map (CommRingCat.ofHom ρ)))
    (hrel : α.hom ≫ f = (Over.pullback (Spec.map (CommRingCat.ofHom κ))).map g ≫ β.hom)
    (θ : K' →+* T) (y : PtsAt X₀ (θ.comp κ0)) :
    evalOmega κ0 κ0 X₀ Y₀ f θ rfl rfl y =
      evalOmega ρ ρ X₀ Y₀ g (θ.comp κ) (by rw [RingHom.comp_assoc, hκ])
        (by rw [RingHom.comp_assoc, hκ]) y := by
  have hθ1 : (θ.comp κ).comp ρ = θ.comp κ0 := by rw [RingHom.comp_assoc, hκ]
  set q := pullLift ρ X₀ (θ.comp κ) hθ1 y with hq
  set q' := pullLift κ (BbcG ρ X₀) θ rfl q with hq'
  have e1 : q' ≫ α.hom = pullLift κ0 X₀ θ rfl y := by
    apply pullProj_injective κ0 X₀ θ rfl
    rw [pullProj_pullLift]
    have h1 : pullProj ρ X₀ (θ.comp κ) hθ1 (pullProj κ (BbcG ρ X₀) θ rfl q') = y := by
      rw [hq', pullProj_pullLift, hq, pullProj_pullLift]
    rw [← h1]
    apply Over.OverMorphism.ext
    simp only [pullProj, Over.comp_left, Over.homMk_left, Category.assoc]
    rw [hα]
  have e2 : ∀ w : PtsAt (BbcG κ (BbcG ρ Y₀)) θ,
      pullProj κ0 Y₀ θ rfl (w ≫ β.hom) =
        pullProj ρ Y₀ (θ.comp κ) hθ1 (pullProj κ (BbcG ρ Y₀) θ rfl w) := by
    intro w
    apply Over.OverMorphism.ext
    simp only [pullProj, Over.comp_left, Over.homMk_left, Category.assoc]
    rw [hβ]
  unfold evalOmega
  rw [← e1, Category.assoc, hrel, ← Category.assoc, e2, pullProj_comp_map, hq', pullProj_pullLift]

end Rel

section Mul

variable {B B' R : Type u} [CommRing B] [CommRing B'] [CommRing R]
  {U V : Over (Spec (CommRingCat.of B))} [GrpObj U] [GrpObj V]

theorem mul_comp_of_baseChange_eq (ρ' : B →+* B') (g : U ⟶ V)
    (h : (Over.pullback (Spec.map (CommRingCat.ofHom ρ'))).map
        ((fst U U ≫ g) * (snd U U ≫ g)) =
      (Over.pullback (Spec.map (CommRingCat.ofHom ρ'))).map ((fst U U * snd U U) ≫ g))
    (ω : B' →+* R) {θ : B →+* R} (hθ : ω.comp ρ' = θ) (z₁ z₂ : PtsAt U θ) :
    (z₁ * z₂) ≫ g = (z₁ ≫ g) * (z₂ ≫ g) := by
  set z : (Over.mk (Spec.map (CommRingCat.ofHom θ)) : Over (Spec (CommRingCat.of B))) ⟶ U ⊗ U :=
    lift z₁ z₂ with hz
  have h1 : z ≫ ((fst U U ≫ g) * (snd U U ≫ g)) = z ≫ ((fst U U * snd U U) ≫ g) := by
    have := congrArg (fun w => pullProj ρ' V ω hθ (pullLift ρ' (U ⊗ U) ω hθ z ≫ w)) h
    simp only [pullProj_comp_map, pullProj_pullLift] at this
    exact this
  have e1 : z ≫ ((fst U U ≫ g) * (snd U U ≫ g)) = (z₁ ≫ g) * (z₂ ≫ g) := by
    rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, hz, lift_fst, lift_snd]
  have e2 : z ≫ ((fst U U * snd U U) ≫ g) = (z₁ * z₂) ≫ g := by
    rw [← Category.assoc, MonObj.comp_mul, hz, lift_fst, lift_snd]
  exact e2.symm.trans (h1.symm.trans e1)

end Mul

end KLOS.Descent.E123

end
