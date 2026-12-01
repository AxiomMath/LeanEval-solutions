module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Combinatorics.Quiver.ReflQuiver

set_option maxSynthPendingDepth 3

/-!
# Base change of a limit of schemes over a base

If `P = lim Eⱼ` (cofiltered) with compatible maps `uⱼ : Eⱼ ⟶ B`, `w : P ⟶ B`, then for `x : X ⟶ B`,
`X ×_B P = lim (X ×_B Eⱼ)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent

section

variable {J : Type u} [Category.{u} J] {B X : Scheme.{u}} (x : X ⟶ B) (E : J ⥤ Scheme.{u})
  (u : E ⟶ (Functor.const J).obj B)

lemma u_comp {j j' : J} (f : j ⟶ j') : E.map f ≫ u.app j' = u.app j := by
  simpa using (u.naturality f).symm

/-- the transition map `X ×_B Eⱼ ⟶ X ×_B Eⱼ'`. -/
def pbMap {j j' : J} (f : j ⟶ j') : pullback x (u.app j) ⟶ pullback x (u.app j') :=
  pullback.lift (pullback.fst x (u.app j)) (pullback.snd x (u.app j) ≫ E.map f)
    (by rw [Category.assoc, u_comp]; exact pullback.condition)

@[reassoc (attr := simp)] lemma pbMap_fst {j j' : J} (f : j ⟶ j') :
    pbMap x E u f ≫ pullback.fst x (u.app j') = pullback.fst x (u.app j) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma pbMap_snd {j j' : J} (f : j ⟶ j') :
    pbMap x E u f ≫ pullback.snd x (u.app j') = pullback.snd x (u.app j) ≫ E.map f :=
  pullback.lift_snd _ _ _

/-- the diagram `j ↦ X ×_B Eⱼ`. -/
abbrev pbDiagram : J ⥤ Scheme.{u} where
  obj j := pullback x (u.app j)
  map f := pbMap x E u f
  map_id j := by
    apply pullback.hom_ext <;> simp
  map_comp f g := by
    apply pullback.hom_ext <;> simp

@[reassoc (attr := simp)] lemma pbDiagram_map_fst {j j' : J} (f : j ⟶ j') :
    (pbDiagram x E u).map f ≫ pullback.fst x (u.app j') = pullback.fst x (u.app j) :=
  pbMap_fst x E u f

@[reassoc (attr := simp)] lemma pbDiagram_map_snd {j j' : J} (f : j ⟶ j') :
    (pbDiagram x E u).map f ≫ pullback.snd x (u.app j') =
      pullback.snd x (u.app j) ≫ E.map f :=
  pbMap_snd x E u f

instance pbDiagram_isAffineHom {j j' : J} (f : j ⟶ j') [IsAffineHom (E.map f)] :
    IsAffineHom ((pbDiagram x E u).map f) := by
  have h : IsPullback ((pbDiagram x E u).map f) (pullback.snd x (u.app j))
      (pullback.snd x (u.app j')) (E.map f) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst x (u.app j')) (h₂₂ := u.app j')
      ?_ (by simp) (IsPullback.of_hasPullback x (u.app j'))
    rw [pbDiagram_map_fst, u_comp]
    exact IsPullback.of_hasPullback x (u.app j)
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip ‹_›

variable {x E u}
variable (c : Cone E) (w : c.pt ⟶ B) (hw : ∀ j, c.π.app j ≫ u.app j = w)

/-- the leg `X ×_B P ⟶ X ×_B Eⱼ`. -/
def pbLeg (j : J) : pullback x w ⟶ pullback x (u.app j) :=
  pullback.lift (pullback.fst x w) (pullback.snd x w ≫ c.π.app j)
    (by rw [Category.assoc, hw]; exact pullback.condition)

@[reassoc (attr := simp)] lemma pbLeg_fst (j : J) :
    pbLeg c w hw (x := x) (u := u) j ≫ pullback.fst x (u.app j) = pullback.fst x w :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] lemma pbLeg_snd (j : J) :
    pbLeg c w hw (x := x) (u := u) j ≫ pullback.snd x (u.app j) =
      pullback.snd x w ≫ c.π.app j :=
  pullback.lift_snd _ _ _

/-- the cone `X ×_B P` over `j ↦ X ×_B Eⱼ`. -/
abbrev pbCone : Cone (pbDiagram x E u) where
  pt := pullback x w
  π :=
  { app := fun j => pbLeg c w hw j
    naturality := fun {j j'} f => by
      apply pullback.hom_ext
      · simp
      · simp }

@[simp] lemma pbCone_app (j : J) :
    (pbCone (x := x) (u := u) c w hw).π.app j = pbLeg c w hw j := rfl

variable [IsCofiltered J]

/-- Base change of a limit cone over a cofiltered diagram is a limit cone: `pbCone c w hw` is a limit cone whenever `c` is. -/
def pbConeIsLimit (hc : IsLimit c) : IsLimit (pbCone (x := x) (u := u) c w hw) := by
  have hfst : ∀ (s : Cone (pbDiagram x E u)) (j j' : J),
      s.π.app j ≫ pullback.fst x (u.app j) = s.π.app j' ≫ pullback.fst x (u.app j') := by
    intro s j j'
    let k := IsCofiltered.min j j'
    let f := IsCofiltered.minToLeft j j'
    let g := IsCofiltered.minToRight j j'
    have h1 := s.w f
    have h2 := s.w g
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at h1 h2
    rw [← h1, ← h2]
    simp
  have j0 : J := Classical.choice IsCofiltered.nonempty
  let sE (s : Cone (pbDiagram x E u)) : Cone E :=
    { pt := s.pt
      π := { app := fun j => s.π.app j ≫ pullback.snd x (u.app j)
             naturality := fun {j j'} f => by
               have h1 := s.w f
               simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp] at h1
               simp [← h1] } }
  have hcomm : ∀ (s : Cone (pbDiagram x E u)),
      (s.π.app j0 ≫ pullback.fst x (u.app j0)) ≫ x = hc.lift (sE s) ≫ w := by
    intro s
    rw [← hw j0, ← Category.assoc, hc.fac (sE s) j0]
    simp [sE, pullback.condition]
  refine IsLimit.mk (fun s => pullback.lift (s.π.app j0 ≫ pullback.fst x (u.app j0))
    (hc.lift (sE s)) (hcomm s)) ?_ ?_
  · intro s j
    apply pullback.hom_ext
    · show (_ ≫ pbLeg c w hw j) ≫ _ = _
      rw [Category.assoc, pbLeg_fst, pullback.lift_fst]
      exact hfst s j0 j
    · show (_ ≫ pbLeg c w hw j) ≫ _ = _
      rw [Category.assoc, pbLeg_snd, pullback.lift_snd_assoc]
      exact hc.fac (sE s) j
  · intro s m hm
    have hm' : ∀ j, (m : s.pt ⟶ pullback x w) ≫ pbLeg c w hw j = s.π.app j := hm
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← hm' j0, Category.assoc, pbLeg_fst]
    · rw [pullback.lift_snd]
      apply hc.uniq (sE s)
      intro j
      show (m ≫ pullback.snd x w) ≫ c.π.app j = s.π.app j ≫ pullback.snd x (u.app j)
      rw [Category.assoc, ← pbLeg_snd (x := x) c w hw j, ← Category.assoc, hm' j]

end

end KLOS.Descent

end
