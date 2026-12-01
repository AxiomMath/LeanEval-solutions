module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityRamification.ResolutionSpreadOutProjective
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCoverSpreading.GenericFibre
public import StacksFrontier.AlgebraicGeometry.HQuasiProjectiveDimensionOne.Basic
public import StacksFrontier.AlgebraicGeometry.LocallyProjectiveCoherentImage.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphHelpers

set_option maxSynthPendingDepth 3

/-!
# Generic projectivity of a family of curves (helpers for `exists_projective_open`)

If `q : X ⟶ S` is proper, `S` integral locally Noetherian and the generic fibre has dimension
`≤ 1`, then `q` is H-projective over a neighbourhood of the generic point.  The generic fibre
`X_η ⟶ Spec 𝒪_{S,η}` is a proper scheme of dimension `≤ 1` over a field, hence H-projective
(`isProjectiveMorphism_of_isProper_of_topologicalKrullDim_le_one`, Tag 0A26), and a closed
immersion into `ℙⁿ` spreads out over a neighbourhood of `η`
(`exists_hom_isProjectiveMorphism_model`, Tag 01ZM + 01ZP).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji.SP

theorem topDim_pullback_stalk {X S : Scheme.{u}} [IsIntegral S] (q : X ⟶ S) (J : S.Opens)
    (hJ : genericPoint S ∈ J) :
    topologicalKrullDim ((pullback (q ∣_ J) (J.fromSpecStalkOfMem (genericPoint S) hJ) : Scheme.{u}) : Type u) =
      topologicalKrullDim (q.fiber (genericPoint S)) := by
  have h1 := IsPullback.of_hasPullback (q ∣_ J) (J.fromSpecStalkOfMem (genericPoint S) hJ)
  have h2 := (h1.flip.paste_vert (isPullback_morphismRestrict q J)).flip
  rw [Scheme.Opens.fromSpecStalkOfMem_ι] at h2
  haveI : IsIso (S.residue (genericPoint S)) := isIso_residue_genericPoint S
  haveI : IsIso (Spec.map (S.residue (genericPoint S))) := inferInstance
  haveI : IsIso (pullback.fst (pullback.snd q (S.fromSpecStalk (genericPoint S)))
      (Spec.map (S.residue (genericPoint S)))) := inferInstance
  let e : (pullback (q ∣_ J) (J.fromSpecStalkOfMem (genericPoint S) hJ) : Scheme.{u}) ≅
      q.fiber (genericPoint S) :=
    h2.isoPullback ≪≫ (asIso (pullback.fst (pullback.snd q (S.fromSpecStalk (genericPoint S)))
      (Spec.map (S.residue (genericPoint S))))).symm ≪≫
      pullbackLeftPullbackSndIso q (S.fromSpecStalk (genericPoint S))
        (Spec.map (S.residue (genericPoint S)))
  exact IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph

theorem projective_of_arrow_iso {X Y X' Y' : Scheme.{u}} {g : X ⟶ Y} {g' : X' ⟶ Y'}
    (e : Arrow.mk g ≅ Arrow.mk g') (hg : IsProjectiveMorphism g) : IsProjectiveMorphism g' :=
  hg.of_iso (Arrow.leftFunc.mapIso e) (Arrow.rightFunc.mapIso e) (Arrow.w e.hom)

theorem isProjectiveMorphism_generic {X S : Scheme.{u}} [IsIntegral S] (q : X ⟶ S) [IsProper q]
    (J : S.Opens) (hJ : genericPoint S ∈ J)
    (hfib : topologicalKrullDim (q.fiber (genericPoint S)) ≤ 1) :
    IsProjectiveMorphism (pullback.snd (q ∣_ J) (J.fromSpecStalkOfMem (genericPoint S) hJ)) := by
  have hfield : IsField (S.presheaf.stalk (genericPoint S)) :=
    isField_stalk_of_closure_mem_irreducibleComponents S _
      (by simp [irreducibleComponents_eq_singleton])
  letI : Field (S.presheaf.stalk (genericPoint S)) := hfield.toField
  haveI : IsProper (q ∣_ J) :=
    MorphismProperty.of_isPullback (P := @IsProper) (isPullback_morphismRestrict q J).flip
      inferInstance
  haveI : IsProper (pullback.snd (q ∣_ J) (J.fromSpecStalkOfMem (genericPoint S) hJ)) :=
    inferInstance
  exact Stacks.HQuasiProjectiveDimensionOne.isProjectiveMorphism_of_isProper_of_topologicalKrullDim_le_one
    (k := S.presheaf.stalk (genericPoint S))
    (pullback.snd (q ∣_ J) (J.fromSpecStalkOfMem (genericPoint S) hJ))
    ((topDim_pullback_stalk q J hJ).trans_le hfib)

theorem exists_projective_open_general {X S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S]
    (q : X ⟶ S) [IsProper q]
    (hfib : topologicalKrullDim (q.fiber (genericPoint S)) ≤ 1) :
    ∃ V : S.Opens, genericPoint S ∈ V ∧ IsProjectiveMorphism (q ∣_ V) := by
  obtain ⟨j⟩ := (inferInstance : Nonempty (AffineOpenNhds S (genericPoint S)))
  let Z : Over ((affineOpenNhdsDiagram S (genericPoint S)).obj j) :=
    Over.mk ((preimageAffineOpenNhdsDiagramToBase q (genericPoint S)).app j)
  have hZp : IsProper Z.hom := by
    change IsProper (q ∣_ j.opens)
    exact MorphismProperty.of_isPullback (P := @IsProper) (isPullback_morphismRestrict q j.opens).flip
      inferInstance
  haveI : IsLocallyNoetherian ((affineOpenNhdsDiagram S (genericPoint S)).obj j) := by
    change IsLocallyNoetherian j.opens.toScheme
    infer_instance
  have hfp : FinitePresentation Z.hom := by
    haveI := hZp
    refine ⟨inferInstance, inferInstance, inferInstance⟩
  have hg := isProjectiveMorphism_generic q j.opens j.mem_opens hfib
  obtain ⟨k, h, hk⟩ := exists_hom_isProjectiveMorphism_model S (genericPoint S)
    (pullback.snd Z.hom ((specStalkCone S (genericPoint S)).π.app j)) hg Z hfp (Iso.refl _)
  have hle : k.opens ≤ j.opens := AffineOpenNhds.opens_le h
  refine ⟨k.opens, k.mem_opens, ?_⟩
  have hmap : (affineOpenNhdsDiagram S (genericPoint S)).map h = S.homOfLE hle := rfl
  rw [hmap] at hk
  haveI : IsOpenImmersion (S.homOfLE hle) := inferInstance
  have A1 := projective_of_arrow_iso
    (morphismRestrictOpensRange (q ∣_ j.opens) (S.homOfLE hle)).symm hk
  have A2 := projective_of_arrow_iso
    (morphismRestrictRestrict q j.opens (S.homOfLE hle).opensRange) A1
  have hEq : j.opens.ι ''ᵁ (S.homOfLE hle).opensRange = k.opens := by
    ext x
    simp only [Scheme.Hom.coe_image, Scheme.Hom.coe_opensRange, Set.mem_image, Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨y, ⟨z, hz⟩, rfl⟩
      rw [← hz, ← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      exact z.2
    · intro hx
      refine ⟨⟨x, hle hx⟩, ⟨⟨x, hx⟩, ?_⟩, rfl⟩
      exact Scheme.homOfLE_apply' hle x hx
  exact projective_of_arrow_iso (morphismRestrictEq q hEq) A2

theorem projective_restrict_le {X S : Scheme.{u}} (q : X ⟶ S) {V V' : S.Opens} (hle : V' ≤ V)
    (h : IsProjectiveMorphism (q ∣_ V)) : IsProjectiveMorphism (q ∣_ V') := by
  have A := h.restrict (V.ι ⁻¹ᵁ V')
  have A2 := projective_of_arrow_iso (morphismRestrictRestrict q V (V.ι ⁻¹ᵁ V')) A
  have hEq : V.ι ''ᵁ (V.ι ⁻¹ᵁ V') = V' := by
    ext x
    simp only [Scheme.Hom.coe_image, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hle hx⟩, hx, rfl⟩
  exact projective_of_arrow_iso (morphismRestrictEq q hEq) A2

theorem exists_projective_open_Pn {k : Type u} [Field k] {m : ℕ}
    {X' : Scheme.{u}} (q : X' ⟶ projectiveSpaceOver m (Spec (.of k))) [IsProper q]
    (hfib : topologicalKrullDim (q.fiber (genericPoint _)) = 1) :
    ∃ V : (projectiveSpaceOver m (Spec (.of k))).Opens, Nonempty V ∧
      ∀ V' : (projectiveSpaceOver m (Spec (.of k))).Opens, V' ≤ V →
        IsProjectiveMorphism (q ∣_ V') := by
  obtain ⟨V, hV, h⟩ := exists_projective_open_general q hfib.le
  exact ⟨V, ⟨⟨_, hV⟩⟩, fun V' hV' => projective_restrict_le q hV' h⟩

end KLOS.Ji.SP
end
