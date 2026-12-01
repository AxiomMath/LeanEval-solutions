module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Conn.Normal

set_option maxSynthPendingDepth 3

/-!
# Generic base-change helpers for `KernelExt.lean` (targets `settingPn_bc`, `baseLocus_bc`, ...)

Everything here is stated for abstract cartesian squares and does not mention the definitions of
`KernelExt.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji.BC

/-- The morphism `Spec K ⟶ Spec k` induced by a ring map between fields is surjective. -/
instance surjective_specMap_field {k K : Type u} [Field k] [Field K] (φ : k →+* K) :
    Surjective (Spec.map (CommRingCat.ofHom φ)) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
  refine ⟨y, ?_⟩
  have : Subsingleton (Spec (CommRingCat.of k)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact Subsingleton.elim _ _

/-- H-projectivity is stable under base change along a cartesian square. -/
theorem isProjectiveMorphism_of_isPullback {P X Y S : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback fst snd f g) (hf : IsProjectiveMorphism f) :
    IsProjectiveMorphism snd := by
  have h1 := IsProjectiveMorphism.baseChange hf g
  refine IsProjectiveMorphism.of_iso h.isoPullback.symm (Iso.refl _) ?_ h1
  simp

/-- Connectedness of all geometric fibres is stable under base change along a cartesian square. -/
theorem geomConnectedFibres_of_isPullback {T U T' U' : Scheme.{u}} {π : T ⟶ U} {π' : T' ⟶ U'}
    {d : T' ⟶ T} {c : U' ⟶ U} (h : IsPullback d π' π c)
    (hπ : KLOS.Neron.GeomConnectedFibres π) : KLOS.Neron.GeomConnectedFibres π' := by
  intro L _ y
  have h2 : IsPullback (pullback.fst π' y ≫ d) (pullback.snd π' y) π (y ≫ c) :=
    IsPullback.paste_horiz (IsPullback.of_hasPullback π' y) h
  have := hπ L (y ≫ c)
  exact (Scheme.homeoOfIso h2.isoPullback).symm.connectedSpace_iff.1 this

/-- A morphism `l : A ×_{S} S' ⟶ P'` into a cartesian model `P'` of `P ×_S S'` which is compatible
with both projections is itself the base change of `a : A ⟶ P` (here `hh : a ≫ sk = h'` says that
`A` lies over `S` through `h'`). -/
theorem isPullback_of_lift {A Pk PK Sk SK : Scheme.{u}} {pMap : PK ⟶ Pk} {sK : PK ⟶ SK}
    {sk : Pk ⟶ Sk} {g : SK ⟶ Sk} (hP : IsPullback pMap sK sk g) (a : A ⟶ Pk)
    {h' : A ⟶ Sk} (hh : a ≫ sk = h') {l : pullback h' g ⟶ PK}
    (h1 : l ≫ pMap = pullback.fst h' g ≫ a) (h2 : l ≫ sK = pullback.snd h' g) :
    IsPullback l (pullback.fst h' g) pMap a := by
  subst hh
  refine IsPullback.of_right (h₁₂ := sK) (h₂₂ := sk) (v₁₃ := g) ?_ h1 hP.flip
  rw [h2]
  exact (IsPullback.of_hasPullback (a ≫ sk) g).flip

/-- Surjectivity is stable under base change along a cartesian square. -/
theorem surjective_fst_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) (hg : Function.Surjective g) :
    Function.Surjective fst := by
  haveI : Surjective g := ⟨hg⟩
  haveI : Surjective fst := MorphismProperty.of_isPullback (P := @Surjective) h.flip ‹_›
  exact Surjective.surj

/-- **Finite closed subsets of a finite-type `k`-scheme have finite preimage in `X_K`.**  The
reduced closed subscheme `Z` on `B` is finite type with finitely many points over `k`, hence finite;
its base change `Z_K → Spec K` is finite, so has finite source. -/
theorem finite_preimage_baseChange {X : Scheme.{u}} {k K : Type u} [Field k] [Field K]
    (φ : k →+* K) (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] {B : Set X}
    (hB : IsClosed B) (hfin : B.Finite) :
    (pullback.fst f (Spec.map (CommRingCat.ofHom φ)) ⁻¹' B).Finite := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨B, hB⟩ : TopologicalSpace.Closeds X)
  let ι := I.subschemeι
  have hrange : Set.range ι = B := by
    rw [I.range_subschemeι]; simp [I, hB.closure_eq]
  haveI : Finite I.subscheme := by
    have : Finite (Set.range ι) := hrange ▸ hfin.to_subtype
    exact Finite.of_injective (fun z => (⟨ι z, z, rfl⟩ : Set.range ι)) (fun a b h =>
      ι.isEmbedding.injective (Subtype.mk.inj h))
  haveI : LocallyOfFiniteType (ι ≫ f) := inferInstance
  haveI : LocallyQuasiFinite (ι ≫ f) :=
    LocallyQuasiFinite.of_finite_preimage_singleton (ι ≫ f) fun x => Set.toFinite _
  haveI : CompactSpace I.subscheme := inferInstance
  haveI : IsFinite (ι ≫ f) := IsFinite.of_locallyQuasiFinite _
  let sK := Spec.map (CommRingCat.ofHom φ)
  have h1 := IsPullback.paste_vert (IsPullback.of_hasPullback ι (pullback.fst f sK))
    (IsPullback.of_hasPullback f sK)
  haveI : IsFinite (pullback.snd ι (pullback.fst f sK) ≫ pullback.snd f sK) :=
    MorphismProperty.of_isPullback (P := @IsFinite) h1 inferInstance
  have h2 := (pullback.snd ι (pullback.fst f sK) ≫ pullback.snd f sK).finite_preimage
    (s := Set.univ) Set.finite_univ
  rw [Set.preimage_univ] at h2
  have h4 := h2.image (pullback.snd ι (pullback.fst f sK))
  rw [Set.image_univ, Scheme.Pullback.range_snd, hrange] at h4
  exact h4

/-- **Being an isomorphism over an open set is stable under base change**: if `a : P' ⟶ Q'` is the
base change of `b : P ⟶ Q` along `π₂ : Q' ⟶ Q` and `b` is an isomorphism over `U`, then `a` is an
isomorphism over every open `W ≤ π₂⁻¹ U`. -/
theorem isIso_morphismRestrict_of_isPullback {P' P Q' Q : Scheme.{u}} {a : P' ⟶ Q'} {b : P ⟶ Q}
    {π₁ : P' ⟶ P} {π₂ : Q' ⟶ Q} (h : IsPullback a π₁ π₂ b) (U : Q.Opens) (W : Q'.Opens)
    (hW : W ≤ π₂ ⁻¹ᵁ U) [IsIso (b ∣_ U)] : IsIso (a ∣_ W) := by
  have hle : a ⁻¹ᵁ W ≤ π₁ ⁻¹ᵁ (b ⁻¹ᵁ U) := by
    intro x hx
    have h1 : (π₂ (a x)) ∈ U := hW hx
    show b (π₁ x) ∈ U
    rwa [← Scheme.Hom.comp_apply, ← h.w, Scheme.Hom.comp_apply]
  have hP := Scheme.Hom.isPullback_resLE h (US := U) (UT := b ⁻¹ᵁ U) (UX := W)
    (le_refl _) hW (UY := a ⁻¹ᵁ W) (by rw [inf_eq_left.2 hle])
  simp only [Scheme.Hom.resLE_eq_morphismRestrict] at hP
  exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme) hP.flip
    (inferInstance : IsIso (b ∣_ U))

/-- **Fibre products commute with base change**: if `X' = X ×_S S'` and `Y' = Y ×_S S'`, then
`X' ×_{S'} Y' = (X ×_S Y) ×_S S'`. -/
theorem isPullback_pullback_map {S S' X Y X' Y' : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    {f' : X' ⟶ S'} {g' : Y' ⟶ S'} {s : S' ⟶ S} {pX : X' ⟶ X} {pY : Y' ⟶ Y}
    (hX : IsPullback pX f' f s) (hY : IsPullback pY g' g s) :
    IsPullback (pullback.map f' g' f g pX pY s hX.w.symm hY.w.symm)
      (pullback.fst f' g' ≫ f') (pullback.fst f g ≫ f) s := by
  have hw : pullback.map f' g' f g pX pY s hX.w.symm hY.w.symm ≫ pullback.fst f g ≫ f =
      (pullback.fst f' g' ≫ f') ≫ s := by
    rw [pullback.map_fst_assoc, hX.w, Category.assoc]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw) ?_
  refine PullbackCone.isLimitAux' _ fun c => ?_
  have hc : c.fst ≫ pullback.fst f g ≫ f = c.snd ≫ s := c.condition
  have hc' : c.fst ≫ pullback.snd f g ≫ g = c.snd ≫ s := by
    rw [← pullback.condition]; exact hc
  let zX : c.pt ⟶ X' := hX.lift (c.fst ≫ pullback.fst f g) c.snd (by simpa using hc)
  let zY : c.pt ⟶ Y' := hY.lift (c.fst ≫ pullback.snd f g) c.snd (by simpa using hc')
  have hzX : zX ≫ pX = c.fst ≫ pullback.fst f g := hX.lift_fst _ _ _
  have hzX' : zX ≫ f' = c.snd := hX.lift_snd _ _ _
  have hzY : zY ≫ pY = c.fst ≫ pullback.snd f g := hY.lift_fst _ _ _
  have hzY' : zY ≫ g' = c.snd := hY.lift_snd _ _ _
  refine ⟨pullback.lift zX zY (by rw [hzX', hzY']), ?_, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · erw [Category.assoc, pullback.map_fst f' g' f g pX pY s hX.w.symm hY.w.symm, pullback.lift_fst_assoc, hzX]
    · erw [Category.assoc, pullback.map_snd f' g' f g pX pY s hX.w.symm hY.w.symm, pullback.lift_snd_assoc, hzY]
  · show pullback.lift zX zY _ ≫ pullback.fst f' g' ≫ f' = c.snd
    rw [pullback.lift_fst_assoc, hzX']
  · intro m hm1 hm2
    have e1 : m ≫ pullback.map f' g' f g pX pY s hX.w.symm hY.w.symm = c.fst := hm1
    have e2 : m ≫ pullback.fst f' g' ≫ f' = c.snd := hm2
    refine pullback.hom_ext (f := f') (g := g') ?_ ?_
    · refine hX.hom_ext ?_ ?_
      · rw [pullback.lift_fst, hzX, ← e1]
        erw [Category.assoc, Category.assoc, pullback.map_fst f' g' f g pX pY s hX.w.symm hY.w.symm]
        all_goals (rfl)
      · erw [pullback.lift_fst, hzX', Category.assoc]; exact e2
    · refine hY.hom_ext ?_ ?_
      · rw [pullback.lift_snd, hzY, ← e1]
        erw [Category.assoc, Category.assoc, pullback.map_snd f' g' f g pX pY s hX.w.symm hY.w.symm]
        all_goals (rfl)
      · erw [pullback.lift_snd, hzY', Category.assoc]
        exact (congrArg (m ≫ ·) (pullback.condition (f := f') (g := g')).symm).trans e2

end KLOS.Ji.BC

end
