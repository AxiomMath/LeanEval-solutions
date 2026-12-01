module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadSmoothAuxPB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadHyp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Dim
public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.FlatTower

set_option maxSynthPendingDepth 3

/-!
# Flatness of the graph closure over the rational points in `G`

Helpers for `graphToLine_flat_at`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- For `u ∈ G`, the section `s₀ + u s₁` is nonzero: otherwise the member `C_u` would be all of
the two-dimensional `S`, contradicting that it is smooth of relative dimension one over `K`. -/
theorem pencilSec_ne_zero (H : PencilHyp gS L s₀ s₁ r p V G J B) (u : K) (hu : u ∈ G) :
    pencilSec L s₀ s₁ u gS ≠ 0 := by
  intro h0
  haveI : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L :=
    ‹SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L›
  have hZ := fun {T : Scheme.{u}} (h : T ⟶ S) =>
    (Stacks.Divisors.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme S L
      (pencilSec L s₀ s₁ u gS) h).symm
  have hid : ∃ g : S ⟶ (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subscheme,
      g ≫ (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι = 𝟙 S := by
    apply (hZ (𝟙 S)).2
    rw [h0]
    exact map_zero _
  obtain ⟨g, hg⟩ := hid
  haveI : IsSplitEpi (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι :=
    ⟨⟨⟨g, hg⟩⟩⟩
  haveI : IsIso (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι :=
    isIso_of_mono_of_isSplitEpi _
  haveI := H.hG u hu |>.2.2.1
  haveI : SmoothOfRelativeDimension 1 gS := by
    have h := (smoothOfRelativeDimension_isStableUnderBaseChange.{u} 1).respectsIso
    have := (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension 1)
      (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L s₀ s₁ u gS)).subschemeι gS).1
    exact this (H.hG u hu).2.2.1
  haveI : Nonempty S := (H.hS.irreducible).toNonempty
  have h2 := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 gS
  rw [H.hdim] at h2
  norm_num at h2

/-- A rational point of a scheme over a field `K` is a `κ(y)`-point with `κ(y) = K`. -/
theorem exists_residue_iso {K : Type u} [Field K] {X : Scheme.{u}} (g : X ⟶ Spec (.of K))
    (ξ : Spec (.of K) ⟶ X) (hξ : ξ ≫ g = 𝟙 _) :
    ∃ (y : X) (φ : X.residueField y ⟶ .of K), IsIso (Spec.map φ) ∧
      ξ = Spec.map φ ≫ X.fromSpecResidueField y := by
  set y := (Scheme.SpecToEquivOfField K X ξ).1 with hy
  set φ := (Scheme.SpecToEquivOfField K X ξ).2 with hφ
  have hξ' : ξ = Spec.map φ ≫ X.fromSpecResidueField y :=
    ((Scheme.SpecToEquivOfField K X).symm_apply_apply ξ).symm
  refine ⟨y, φ, ?_, hξ'⟩
  obtain ⟨ψ', hψ'⟩ := Functor.map_surjective Scheme.Spec (X := Opposite.op (X.residueField y))
    (Y := Opposite.op (CommRingCat.of K)) (X.fromSpecResidueField y ≫ g)
  set ψ : CommRingCat.of K ⟶ X.residueField y := ψ'.unop
  have h1 : Spec.map φ ≫ Spec.map ψ = 𝟙 _ := by
    have : Spec.map ψ = X.fromSpecResidueField y ≫ g := hψ'
    rw [this, ← Category.assoc, ← hξ', hξ]
  have h2 : ψ ≫ φ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id]; exact h1
  have h3 : φ ≫ ψ = 𝟙 _ := by
    apply CommRingCat.hom_ext
    ext a
    have h4 : φ.hom (ψ.hom (φ.hom a)) = φ.hom a := by
      have := congrArg (fun f => f.hom (φ.hom a)) h2
      simpa using this
    exact (φ.hom.injective h4)
  exact ⟨Spec.map ψ, h1, by rw [← Spec.map_comp, h3, Spec.map_id]⟩

theorem isPullback_of_iso_base {P X Y Y' Z : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y' ⟶ Z}
    (ε : Y ⟶ Y') [IsIso ε] (h : IsPullback a b f (ε ≫ g)) : IsPullback a (b ≫ ε) f g := by
  exact IsPullback.of_iso h (Iso.refl _) (Iso.refl _) (asIso ε) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

/-- The fibre of `𝔸¹_S ⟶ 𝔸¹_K` over the rational point `u` is `S`, embedded by the section
`x ↦ (x, u)`. -/
theorem isPullback_constSec (gS : S ⟶ Spec (.of K)) (u : K) :
    IsPullback (constSec gS u) gS (AffineSpace.map PUnit.{u+1} gS) (ratLine K u) := by
  have h1 := (AffineSpace.isPullback_map (n := PUnit.{u+1}) gS).flip
  have h2 : IsPullback (constSec gS u ≫ lineToBase S) gS gS (ratLine K u ≫ Line.toSpec K) := by
    rw [constSec_over, ratLine_toSpec]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  exact IsPullback.of_right h2 (constSec_map gS u) h1


/-- Flatness of the composite with an open immersion gives flatness of the stalk map. -/
theorem stalkMap_flat_of_comp_openImmersion {Q Z Y : Scheme.{u}} (ρ : Q ⟶ Z) [IsOpenImmersion ρ]
    (F : Z ⟶ Y) [Flat (ρ ≫ F)] (w₀ : Q) : (F.stalkMap (ρ w₀)).hom.Flat := by
  have hfl : ((ρ ≫ F).stalkMap w₀).hom.Flat := Flat.stalkMap _ w₀
  rw [Scheme.Hom.stalkMap_comp] at hfl
  have : IsIso (ρ.stalkMap w₀) := inferInstanceAs (IsIso (ρ.toLRSHom.stalkMap w₀))
  have hbij : Function.Bijective (ρ.stalkMap w₀).hom :=
    (asIso (ρ.stalkMap w₀)).commRingCatIsoToRingEquiv.bijective
  exact (RingHom.Flat.comp_iff_of_bijective_left hbij).1 hfl

/-- Flatness of a closed subscheme over an open `V` of the ambient scheme gives flatness of the
stalk map of `Z ⟶ Y` at the points over `V`. -/
theorem stalkMap_flat_of_flat_open {P Y : Scheme.{u}} (I : P.IdealSheafData) (m : P ⟶ Y)
    (V : P.Opens) (hV : Flat ((I.comap V.ι).subschemeι ≫ V.ι ≫ m)) (w : I.subscheme)
    (hw : I.subschemeι w ∈ V) : ((I.subschemeι ≫ m).stalkMap w).hom.Flat := by
  have hsq := AlgebraicGeometry.GoodNeighbourhood.isPullback_comap_subschemeι I V.ι
  haveI : IsOpenImmersion ((I.comapIso V.ι).hom ≫ pullback.snd _ _) :=
    MorphismProperty.of_isPullback hsq inferInstance
  obtain ⟨z0, hz0, hz0'⟩ := Scheme.Pullback.exists_preimage_pullback (f := V.ι)
    (g := I.subschemeι) (⟨I.subschemeι w, hw⟩ : V.toScheme) w rfl
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, ((I.comapIso V.ι).hom ≫ pullback.snd _ _) w₀ = w :=
    ⟨(I.comapIso V.ι).inv z0, by
      rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (I.comapIso V.ι).inv, Iso.inv_hom_id]
      exact hz0'⟩
  subst hw₀
  have hw' : ((I.comapIso V.ι).hom ≫ pullback.snd _ _) ≫ I.subschemeι =
      (I.comap V.ι).subschemeι ≫ V.ι := hsq.w.symm
  haveI : Flat (((I.comapIso V.ι).hom ≫ pullback.snd _ _) ≫ I.subschemeι ≫ m) := by
    rw [← Category.assoc, hw', Category.assoc]
    exact hV
  exact stalkMap_flat_of_comp_openImmersion ((I.comapIso V.ι).hom ≫ pullback.snd _ _)
    (I.subschemeι ≫ m) w₀

theorem graphToLine_eq (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K)) :
    graphToLine L s₀ s₁ gS = graphι L s₀ s₁ ≫ AffineSpace.map PUnit.{u+1} gS := rfl

open Stacks.AlgebraicGeometry.PullbackUnit in
theorem pullbackGlobalSections_id_eq_zero_iff (L : S.Modules) (t : Γ(L, ⊤)) :
    pullbackGlobalSections (𝟙 S) L t = 0 ↔ t = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0]; exact map_zero _⟩
  have h3 := pullbackId_hom_pullbackSection S L t
  rw [← pgs_eq_pullbackSection, h0] at h3
  refine h3.symm.trans ?_
  exact map_zero _

/-- **Flatness of the graph closure over the members in `G`** (the statement of
`graphToLine_flat_at`). -/
theorem graphToLine_flat_at_aux (H : PencilHyp gS L s₀ s₁ r p V G J B) (u : K) (hu : u ∈ G)
    (w : graphZ L s₀ s₁) (s : Spec (.of K))
    (hw : (graphToLine L s₀ s₁ gS).base w = (ratLine K u).base s) :
    ((graphToLine L s₀ s₁ gS).stalkMap w).hom.Flat := by
  haveI : SheafOfModules.IsInvertible S.sheaf.obj S.ringCatSheaf.property L :=
    ‹SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L›
  haveI : SheafOfModules.IsInvertible (𝔸(PUnit.{u+1}; S)).sheaf.obj
      (𝔸(PUnit.{u+1}; S)).ringCatSheaf.property
      ((Scheme.Modules.pullback (lineToBase S)).obj L) :=
    Stacks.ChernCap42.isInvertible_sheafObj_modulePullback L (lineToBase S)
  haveI : IsProper gS := H.hS.isProper
  haveI : AlgebraicGeometry.IsIntegral S := H.isIntegral
  haveI : IsLocallyNoetherian S := H.isLocallyNoetherian
  haveI : Flat gS := inferInstance
  haveI : LocallyOfFinitePresentation gS := inferInstance
  haveI : Flat (AffineSpace.map PUnit.{u+1} gS) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := PUnit.{u+1}) gS).flip inferInstance
  haveI : LocallyOfFinitePresentation (AffineSpace.map PUnit.{u+1} gS) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := PUnit.{u+1}) gS).flip inferInstance
  obtain ⟨y, φ, hφ, hξ⟩ := exists_residue_iso (Line.toSpec K) (ratLine K u) (ratLine_toSpec K u)
  haveI := hφ
  have hP0 := isPullback_constSec gS u
  rw [hξ] at hP0
  have hP := isPullback_of_iso_base (Spec.map φ) hP0
  -- the section is nonzero
  have hne : pullbackGlobalSections (𝟙 S ≫ constSec gS u) _ (graphSec L s₀ s₁) ≠ 0 := by
    rw [Ne, pullbackGlobalSections_graphSec_iff gS u L s₀ s₁ (𝟙 S),
      pullbackGlobalSections_id_eq_zero_iff]
    exact pencilSec_ne_zero H u hu
  -- the point of the zero scheme
  set I := Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁) with hI
  have hz : I.subschemeι w ∈ (Stacks.Divisors.zeroScheme 𝔸(PUnit.{u+1}; S) _
      (graphSec L s₀ s₁)).support := by
    exact I.range_subschemeι.subset ⟨w, rfl⟩
  have hzy : AffineSpace.map PUnit.{u+1} gS (I.subschemeι w) = y := by
    have h1 : (graphToLine L s₀ s₁ gS).base w = AffineSpace.map PUnit.{u+1} gS (I.subschemeι w) :=
      by rw [graphToLine_eq]; rfl
    have h2 : ((Spec.map φ ≫ (Line K).fromSpecResidueField y)) s = y := by
      rw [Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply y _
    rw [← h1, hw, hξ]
    exact h2
  obtain ⟨zz, hzz1, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := AffineSpace.map PUnit.{u+1} gS) (g := (Line K).fromSpecResidueField y)
    (I.subschemeι w) (default : Spec ((Line K).residueField y))
    (by rw [hzy]; exact (Scheme.fromSpecResidueField_apply y _).symm)
  have hy₀ : constSec gS u ((𝟙 S : S ⟶ S) (hP.isoPullback.inv zz)) = I.subschemeι w := by
    show constSec gS u (hP.isoPullback.inv zz) = _
    rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_fst]
    exact hzz1
  obtain ⟨V', hzV, hflat⟩ := AlgebraicGeometry.GoodNeighbourhood.exists_flat_zeroScheme_of_isPullback
    (AffineSpace.map PUnit.{u+1} gS) _ (graphSec L s₀ s₁) (I.subschemeι w) hz y hzy
    (constSec gS u) (gS ≫ Spec.map φ) hP (𝟙 S) _ hy₀ hne
  exact stalkMap_flat_of_flat_open I (AffineSpace.map PUnit.{u+1} gS) V' hflat w hzV

end KLOS.Lsim

end
