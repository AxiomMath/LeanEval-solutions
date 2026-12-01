module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.WeilGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Extend
public import StacksFrontier.AlgebraicGeometry.GroupScheme.ZPowDegree

set_option maxSynthPendingDepth 3

/-!
# Weil's theorem for abelian varieties: natural isomorphisms of points come from isomorphisms

The only EXTERNAL input is `KLOS.AV.weil_extension` (a rational map from a smooth variety to an
abelian variety is a morphism), used in `weil_extend_rational`.  Everything else (rigidity, translates of generic points,
injectivity on points, the inverse) is proved in `WeilCore` / `WeilGeneric`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)
open CartesianMonoidalCategory

universe u

namespace KLOS.Neron.Spec

section Weil

variable {K : Type u} [Field K] (J J' : Over (Spec (CommRingCat.of K))) [GrpObj J] [GrpObj J']
  [IsAbelianVariety K J] [IsAbelianVariety K J']

/-- **Weil's extension theorem, generic-point form.**  Every point `t ∈ J'(K(J))` of an abelian
variety `J'` over the function field of an abelian variety `J` (a rational map `J ⇢ J'`, given on
the generic point `ξ : Spec K(J) → J`) is of the form `ξ ≫ Θ₀` for a morphism of `K`-schemes
`Θ₀ : J → J'`.  Proved from `KLOS.AV.weil_extension` (a partial map from a smooth variety to an
abelian variety extends to a morphism) and Mathlib's dictionary between rational maps and
morphisms from the spectrum of the function field (`RationalMap.equivFunctionField`). -/
theorem weil_extend_rational (t : PtsAt J' (gptφ J)) : ∃ Θ0 : J ⟶ J', gptξ J ≫ Θ0 = t := by
  haveI : IsSmoothVariety K J.hom := Stacks.Groupoids.isSmoothVariety_hom J
  have hres : IsIso (J.left.residue (genericPoint J.left)) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, J.left.residue_surjective _⟩
    exact (J.left.residue (genericPoint J.left)).hom.injective
  let ε : Spec (J.left.residueField (genericPoint J.left)) ⟶ Spec J.left.functionField :=
    Spec.map (J.left.residue (genericPoint J.left))
  haveI : IsIso ε := inferInstance
  let f₀ : Spec J.left.functionField ⟶ J'.left := inv ε ≫ t.left
  have hεξ : ε ≫ J.left.fromSpecStalk (genericPoint J.left) =
      J.left.fromSpecResidueField (genericPoint J.left) := rfl
  have hf₀ : f₀ ≫ J'.hom = J.left.fromSpecStalk _ ≫ J.hom := by
    have h1 : t.left ≫ J'.hom = ε ≫ J.left.fromSpecStalk _ ≫ J.hom := by
      rw [← Category.assoc, hεξ, ← gpt_spec]
      exact Over.w t
    simp only [f₀, Category.assoc, h1, IsIso.inv_hom_id_assoc]
  let r : J.left ⤏ J'.left := Scheme.RationalMap.ofFunctionField J.hom J'.hom f₀ hf₀
  have hr : r.compHom J'.hom = J.hom.toRationalMap :=
    ((Scheme.RationalMap.equivFunctionField J.hom J'.hom) ⟨f₀, hf₀⟩).2
  have hfr : r.fromFunctionField = f₀ :=
    Scheme.RationalMap.fromFunctionField_ofFunctionField _ _ _ _
  haveI : r.IsOver (Spec (CommRingCat.of K)) := (Scheme.RationalMap.isOver_iff).2 hr
  obtain ⟨p, hpO, hp⟩ := r.exists_partialMap_over (S := Spec (CommRingCat.of K))
  obtain ⟨φ, hφ⟩ := KLOS.AV.weil_extension J J' p
  refine ⟨φ, ?_⟩
  have h2 : J.left.fromSpecStalk (genericPoint J.left) ≫ φ.left = f₀ := by
    rw [← hfr, ← hp, Scheme.RationalMap.fromFunctionField_toRationalMap]
    show _ = p.domain.fromSpecStalkOfMem _ _ ≫ p.hom
    rw [← hφ, ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, gptξ, Over.homMk_left]
  rw [← hεξ, Category.assoc, h2]
  simp [f₀]

instance isDominant_gptξ : IsDominant (J.left.fromSpecResidueField (genericPoint J.left)) := by
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq]
  have h1 : genericPoint J.left ∈ Set.range (J.left.fromSpecResidueField (genericPoint J.left)) :=
    ⟨IsLocalRing.closedPoint _, Scheme.fromSpecResidueField_apply _ _⟩
  refine Set.eq_univ_of_univ_subset ?_
  rw [← (genericPoint_spec J.left).def]
  exact closure_mono (Set.singleton_subset_iff.2 h1)

/-- **Weil's theorem** (field level): a natural family of group isomorphisms `J(L) ≃ J'(L)` of
points of abelian varieties over `K` is induced by an isomorphism of group schemes `J ≅ J'`.
Proved from `weil_extend_rational`, rigidity and the generic-translate argument. -/
theorem weil_iso_of_pts_aux
    (θ : ∀ {L : Type u} [Field L] (φ : K →+* L), PtsAt J φ ≃* PtsAt J' φ)
    (hθ : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L') (φ : K →+* L) (φ' : K →+* L')
      (h : ρ.comp φ = φ') (w : PtsAt J φ),
      θ φ' (PtsAt.map J ρ h w) = PtsAt.map J' ρ h (θ φ w)) :
    ∃ Θ : J ≅ J', IsMonHom Θ.hom ∧
      ∀ {L : Type u} [Field L] (φ : K →+* L) (w : PtsAt J φ), θ φ w = w ≫ Θ.hom := by
  haveI : IsCommMonObj J := isCommMonObj_of_isProper_of_geometricallyIntegral J
  haveI : IsCommMonObj J' := isCommMonObj_of_isProper_of_geometricallyIntegral J'
  obtain ⟨Θ0, hΘ0⟩ := weil_extend_rational J J' (θ (gptφ J) (gptξ J))
  obtain ⟨H, hH, hHθ⟩ := exists_hom_of_generic (genericData J) θ hθ Θ0 hΘ0
  let θ' : ∀ {L : Type u} [Field L] (φ : K →+* L), PtsAt J' φ ≃* PtsAt J φ :=
    fun φ => (θ φ).symm
  have hθ' : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L') (φ : K →+* L)
      (φ' : K →+* L') (h : ρ.comp φ = φ') (w : PtsAt J' φ),
      θ' φ' (PtsAt.map J' ρ h w) = PtsAt.map J ρ h (θ' φ w) := by
    intro L L' _ _ ρ φ φ' h w
    apply (θ φ').injective
    simp only [θ', MulEquiv.apply_symm_apply]
    rw [hθ, MulEquiv.apply_symm_apply]
  obtain ⟨Θ0', hΘ0'⟩ := weil_extend_rational J' J (θ' (gptφ J') (gptξ J'))
  obtain ⟨H', hH', hHθ'⟩ := exists_hom_of_generic (genericData J') θ' hθ' Θ0' hΘ0'
  have key : ∀ {X Y : Over (Spec (CommRingCat.of K))} [GrpObj X] [GrpObj Y]
      [IsAbelianVariety K X] [IsAbelianVariety K Y] (F G : X ⟶ Y)
      (h : gptξ X ≫ F = gptξ X ≫ G), F = G := by
    intro X Y _ _ _ _ F G h
    apply Over.OverMorphism.ext
    refine ext_of_isDominant_of_isSeparated Y.hom (by rw [Over.w, Over.w])
      (X.left.fromSpecResidueField (genericPoint X.left)) ?_
    have := congrArg Over.Hom.left h
    simpa [gptξ] using this
  have h1 : H ≫ H' = 𝟙 J := by
    apply key
    rw [← Category.assoc, ← hHθ (gptφ J) (gptξ J), ← hHθ' (gptφ J) _, Category.comp_id]
    exact (θ _).symm_apply_apply _
  have h2 : H' ≫ H = 𝟙 J' := by
    apply key
    rw [← Category.assoc, ← hHθ' (gptφ J') (gptξ J'), ← hHθ (gptφ J') _, Category.comp_id]
    exact (θ _).apply_symm_apply _
  exact ⟨⟨H, H', h1, h2⟩, hH, fun φ w => hHθ φ w⟩

end Weil

end KLOS.Neron.Spec

end
