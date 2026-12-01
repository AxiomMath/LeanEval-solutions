module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrictAux3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrictAux1

set_option maxSynthPendingDepth 3

/-!
# `IsMaxConstantPair'` implies `IsMaxConstantPair` (the `f = 1` transport)

Helpers for `isMaxConstantPair_of_isMaxConstantPair'` in `NodesLntAux2`: the localisation map
`Spec A_1 ⟶ Spec A` is an isomorphism, and restriction of a constant pair along it
(`gresτ` with `e = Iso.refl`) is reversible.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

theorem algebraMap_away_one_bijective :
    Function.Bijective (algebraMap A (Localization.Away (1 : A))) :=
  (IsLocalization.atOne A (Localization.Away (1 : A))).bijective

instance locMap_one_isIso : IsIso (locMap (1 : A)) := by
  unfold locMap
  haveI : IsIso (CommRingCat.ofHom (algebraMap A (Localization.Away (1 : A)))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 algebraMap_away_one_bijective
  infer_instance

theorem qMap_one_isIso (X : Over (Spec (CommRingCat.of k))) : IsIso (qMap (1 : A) X) := by
  have h1 : inv (locMap (1 : A)) ≫ specStruct k (Localization.Away (1 : A)) = specStruct k A := by
    rw [← locMap_comp_specStruct (k := k) (1 : A), IsIso.inv_hom_id_assoc]
  refine ⟨pullback.map X.hom (specStruct k A) X.hom (specStruct k (Localization.Away (1 : A)))
    (𝟙 _) (inv (locMap (1 : A))) (𝟙 _) (by simp) (by simpa using h1.symm), ?_, ?_⟩
  · apply pullback.hom_ext <;> simp [qMap]
  · apply pullback.hom_ext <;> simp [qMap]

theorem qMapGen_eq_qMap (X : Over (Spec (CommRingCat.of k))) :
    qMapGen (locMap (1 : A)) (specStruct k A) (specStruct k (Localization.Away (1 : A)))
      (locMap_comp_specStruct 1) X = qMap (1 : A) X := rfl

theorem qMap_naturality (X Y : Over (Spec (CommRingCat.of k))) (h : Y ⟶ X) :
    qMap (1 : A) Y ≫ ((baseChangeFun k A).map h).left =
      ((baseChangeFun k (Localization.Away (1 : A))).map h).left ≫ qMap (1 : A) X := by
  apply pullback.hom_ext
  · simp only [qMap, Over.pullback_obj_left, Over.pullback_map_left, Category.assoc,
      pullback.lift_fst, pullback.map_fst_assoc, Category.comp_id, Category.id_comp,
      pullback.map_fst]
  · simp only [qMap, Over.pullback_map_left, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, pullback.map_snd]

/-- `IsMaxConstantPair'` implies `IsMaxConstantPair` (take `f = 1`; the localisation map
`Spec A_1 ⟶ Spec A` is an isomorphism, and restriction of `τ'` along it is `gresτ`). -/
theorem isMaxConstantPair_of_max' (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
    (τ : (baseChangeFun k A).obj B ⟶ J) (hτ : IsMaxConstantPair' J B τ) :
    IsMaxConstantPair (Over.mk (specStruct k A)) J B τ := by
  refine ⟨hτ.isConstantPair, ?_⟩
  intro B' _ τ' hτ'
  have hinj : Function.Injective (algebraMap A (Localization.Away (1 : A))) :=
    algebraMap_away_one_bijective.1
  haveI : IsMonHom τ' := hτ'.isMonHom
  letI := Jloc.grp (1 : A) J
  let f := locMap (1 : A)
  let e : Jloc (1 : A) J ≅ (Over.pullback f).obj J := Iso.refl _
  haveI : IsMonHom e.hom := inferInstanceAs (IsMonHom (𝟙 _))
  have hh0 := locMap_comp_specStruct (k := k) (1 : A)
  let τ'' := gresτ f (specStruct k A) (specStruct k (Localization.Away (1 : A))) hh0 e τ'
  have hpb := gresτ_isPullback f (specStruct k A) (specStruct k (Localization.Away (1 : A)))
    hh0 e τ'
  have hconst : IsConstantPair (Over.mk (specStruct k (Localization.Away (1 : A)))) (Jloc 1 J) B'
      τ'' := by
    refine ⟨hτ'.abelianVariety, gresτ_isMonHom _ _ _ _ e τ', ?_⟩
    obtain ⟨W, hW, hfin⟩ := hτ'.finiteGenericKernel
    refine ⟨f ⁻¹ᵁ W, preimage_nonempty_of_injective _ hinj W hW, ?_⟩
    have := isFinite_restrict_of_isPullback hpb (J.hom ⁻¹ᵁ W) hfin
    have hset : (e.hom.left ≫ pullback.fst J.hom f) ⁻¹ᵁ (J.hom ⁻¹ᵁ W) =
        (Jloc (1 : A) J).hom ⁻¹ᵁ (f ⁻¹ᵁ W) := by
      ext x
      show J.hom ((e.hom.left ≫ pullback.fst J.hom f) x) ∈ W ↔ f ((Jloc (1 : A) J).hom x) ∈ W
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
      have : (e.hom.left ≫ pullback.fst J.hom f) ≫ J.hom = (Jloc (1 : A) J).hom ≫ f := by
        rw [Category.assoc, pullback.condition, ← Category.assoc]
        congr 1
      rw [this]
    rwa [hset] at this
  have hne : (1 : A) ≠ 0 := by
    obtain ⟨W, ⟨x, _⟩, _⟩ := hτ.isConstantPair.finiteGenericKernel
    haveI : Nontrivial A := (PrimeSpectrum.nonempty_iff_nontrivial (R := A)).1 ⟨x⟩
    exact one_ne_zero
  obtain ⟨n, h, hn, hh, E⟩ := hτ.factors 1 hne B' τ'' hconst
  refine ⟨n, h, hn, hh, ?_⟩
  haveI := qMap_one_isIso (k := k) (A := A) B'
  apply Over.OverMorphism.ext
  rw [← cancel_epi (qMap (1 : A) B'), Over.comp_left, ← Category.assoc]
  erw [qMap_naturality B B' h]
  rw [Category.assoc]
  have hp := gresτ_isPullback f (specStruct k A) (specStruct k (Localization.Away (1 : A)))
    hh0 e (τ' ^ n)
  have hp' := hp.w
  rw [natIsoGen_fst', qMapGen_eq_qMap, gresτ_pow] at hp'
  rw [hp']
  have : e.hom.left = 𝟙 _ := rfl
  rw [this]
  erw [Category.id_comp]
  exact E

end KLOS.Descent
end
