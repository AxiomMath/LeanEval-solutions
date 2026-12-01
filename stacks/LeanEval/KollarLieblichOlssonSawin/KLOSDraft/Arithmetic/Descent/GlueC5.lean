module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceCurveNodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceEval

set_option maxSynthPendingDepth 3

/-!
# G3glue-C, C5 (scheme-level helpers): sections with range inside a section are equal
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.Glue

/-- Two sections `g, e` of a separated morphism `π : Z ⟶ S` over a reduced scheme `S` with
`range g ⊆ range e` are equal. -/
theorem section_eq_of_range_subset {S Z : Scheme.{u}} [IsReduced S] (π : Z ⟶ S) [IsSeparated π]
    (g e : S ⟶ Z) (hg : g ≫ π = 𝟙 S) (he : e ≫ π = 𝟙 S)
    (hr : Set.range g ⊆ Set.range e) : g = e := by
  haveI : IsClosedImmersion e := by
    haveI : IsClosedImmersion (e ≫ π) := by rw [he]; infer_instance
    exact IsClosedImmersion.of_comp e π
  haveI : Surjective (pullback.fst g e) := ⟨by
    intro x
    have : x ∈ Set.range (pullback.fst g e) := by
      rw [Scheme.Pullback.range_fst]; exact hr ⟨x, rfl⟩
    exact this⟩
  haveI : IsIso (pullback.fst g e) := isIso_of_isClosedImmersion_of_surjective _
  have h1 : g = (inv (pullback.fst g e) ≫ pullback.snd g e) ≫ e := by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  have h2 : inv (pullback.fst g e) ≫ pullback.snd g e = 𝟙 S := by
    have := congrArg (· ≫ π) h1
    simp only [Category.assoc, he, Category.comp_id, hg] at this
    exact this.symm
  exact h1.trans (by rw [h2, Category.id_comp])

theorem range_eq_preimage_of_isPullback {P W X T : Scheme.{u}} {gx : P ⟶ W} {sP : P ⟶ T}
    {p : W ⟶ X} {xl : T ⟶ X} (h : IsPullback gx sP p xl) :
    Set.range gx = p ⁻¹' Set.range xl := by
  have hs : Function.Surjective h.isoPullback.hom :=
    (inferInstance : Surjective h.isoPullback.hom).surj
  rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr hs, Set.image_univ, Scheme.Pullback.range_fst]

section Fibre

open KLOS.Descent KLOS.Neron.Spec

variable {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]

theorem range_liftPt_ofId (X : Over (Spec (CommRingCat.of K))) (x : constPts X K) :
    Set.range (liftPt (A := A) (A' := A) (constPtsMap (Algebra.ofId K A) x)).left =
      pullback.fst X.hom (specStruct K A) ⁻¹' Set.range x.left := by
  set a := constPtsMap (Algebra.ofId K A) x with ha
  have f1 := liftPt_left_fst (A := A) (A' := A) a
  have f2 := liftPt_left_snd (A := A) (A' := A) a
  have f2' := f2.trans spec_algebraMap_self
  have f3 : a.left = specStruct K A ≫ x.left := rfl
  have f4 : x.left ≫ X.hom = 𝟙 _ := by
    have := Over.w x
    simpa [specStruct, spec_algebraMap_self] using this
  apply range_eq_preimage_of_isPullback (sP := specStruct K A)
  have β : IsPullback (pullback.snd X.hom (specStruct K A)) (pullback.fst X.hom (specStruct K A))
      (specStruct K A) X.hom := (IsPullback.of_hasPullback X.hom (specStruct K A)).flip
  refine IsPullback.of_right (h₁₂ := pullback.snd X.hom (specStruct K A)) (h₂₂ := X.hom)
    (v₁₃ := specStruct K A) ?_ ?_ β
  · rw [f2', f4]
    haveI : IsIso (𝟙 (Over.mk (specStruct K K)).left) := ⟨⟨𝟙 _, by simp, by simp⟩⟩
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · rw [f1, f3]

end Fibre

end KLOS.Descent.Glue

end
