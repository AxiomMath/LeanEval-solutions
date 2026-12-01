module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadA1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadA2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Proved.GeomIrrNPVar
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase

set_option maxSynthPendingDepth 3

/-!
# Assembly of `exists_spread_model` from the stage model (A1) and the descent lemmas (A2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- The model `X₀ ⊂ ℙᴺ_{k₀}` of a closed immersion, with the very ample bundle `j₀^* 𝒪(1)`
and the identification of its base change with `L₀`. -/
theorem exists_spread_model_aux {f : X ⟶ Spec (.of k)} (hX : NPVar X k f)
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] (hdim : 3 ≤ topologicalKrullDim X)
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀]
    (hL₀ : IsVeryAmpleModule f L₀) {d : ℕ} (hd : 2 ≤ d)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))] :
    ∃ (k₀ : Type u) (_ : Field k₀) (_ : Algebra k₀ k) (_ : CharZero k₀)
      (_ : Algebra.EssFiniteType ℚ k₀)
      (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k₀)) (_ : NPVar X₀ k₀ f₀) (_ : IsIntegral X₀)
      (_ : IsLocallyNoetherian X₀) (_ : IsProper f₀) (_ : 3 ≤ topologicalKrullDim X₀)
      (L₀' : X₀.Modules) (_ : SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2 L₀')
      (_ : IsVeryAmpleModule f₀ L₀')
      (_ : SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2
        (tensorPowModule X₀ L₀' (d : ℤ)))
      (e : Bertini.baseChange f₀ k ≅ X) (_ : e.hom ≫ f = Lefschetz.bcStruct f₀ k),
      Nonempty ((Scheme.Modules.pullback e.hom).obj (tensorPowModule X L₀ (d : ℤ)) ≅
        Lefschetz.bcModule f₀ k (tensorPowModule X₀ L₀' (d : ℤ))) := by
  haveI := hX.charZero
  obtain ⟨N, s, hs, hci⟩ := hL₀
  set j := Stacks.ProjectiveFromSections.toProjectiveSpaceOver s hs f with hjdef
  have hj : j ≫ pullback.fst (terminal.from (Spec (.of k)))
      (terminal.from (projectiveSpaceAtUniverse.{u} N)) = f :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst s hs f
  haveI : IsClosedImmersion j := hci
  have hfp : FinitePresentation f := by
    haveI := locallyOfFiniteType_of_isProjectiveHom hX.proj
    haveI := quasiCompact_of_isProjectiveHom hX.proj
    haveI := isSeparated_of_isProjectiveHom hX.proj
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨k₀, _, _, _, _, X₀, f₀, g, j₀, hfp₀, hpb, hj₀, hgj, hcl₀⟩ :=
    exists_closedImmersion_stage f hfp N j hj
  haveI : LocallyOfFinitePresentation f₀ := hfp₀.1
  have hint : IsIntegral X₀ := isIntegral_of_isPullback_fieldExtension g hpb
  have hnorm : IsNormalScheme X₀ := isNormalScheme_of_isPullback_fieldExtension g hpb hX.normal
  haveI : GeometricallyIrreducible f := Bertini.Tuple.Proved.isGeometricallyIrreducible_of_npvar hX
  haveI : GeometricallyIrreducible f₀ := geometricallyIrreducible_of_isPullback_fieldExtension g hpb
  have hprojM : IsProjectiveMorphism f₀ := ⟨N, j₀, hcl₀, hj₀⟩
  have hproj : IsProjectiveHom f₀ := isProjectiveHom_of_isProjectiveMorphism hprojM
  haveI : IrreducibleSpace X₀ := inferInstance
  have hNP : NPVar X₀ k₀ f₀ :=
    ⟨inferInstance, inferInstance, hnorm, hproj, KLOS.Ji.algClosed_of_geometricallyIrreducible' f₀⟩
  have hLN : IsLocallyNoetherian X₀ := isLocallyNoetherian_of_isProjectiveHom' hproj
  have hProp : IsProper f₀ := isProper_of_isProjectiveHom hproj
  have hdim₀ : 3 ≤ topologicalKrullDim X₀ := by
    rw [← AlgebraicGeometry.topologicalKrullDim_baseChange k₀ k g f f₀ hpb]; exact hdim
  let e : Bertini.baseChange f₀ k ≅ X := hpb.isoPullback.symm
  have he : e.hom ≫ f = Lefschetz.bcStruct f₀ k := hpb.isoPullback_inv_snd
  have heg : e.hom ≫ g = Lefschetz.bcProj f₀ k := hpb.isoPullback_inv_fst
  let t₀ := Stacks.ProjectiveSpaceModuli.pullbackTuple j₀
    (Stacks.ProjectiveSpaceModuli.universalTupleOver N (Spec (.of k₀)))
  let L₀' : X₀.Modules := t₀.bundle
  haveI hinv : IsInvertibleModule X₀ L₀' := t₀.isInvertible
  have hvj : Stacks.ProjectiveFromSections.toProjectiveSpaceOver t₀.coord t₀.generates f₀ = j₀ := by
    symm
    refine (Stacks.ProjectiveSpaceModuli.eq_toProjectiveSpaceOver_iff t₀.coord t₀.generates f₀ j₀).2
      ⟨hj₀, ⟨Iso.refl _, fun i => rfl⟩⟩
  have hva : IsVeryAmpleModule f₀ L₀' := ⟨N, t₀.coord, t₀.generates, by rw [hvj]; exact hcl₀⟩
  obtain ⟨-, α, -⟩ := (Stacks.ProjectiveSpaceModuli.eq_toProjectiveSpaceOver_iff s hs f j).1 hjdef
  have hEq : e.hom ≫ j ≫ projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of k)) =
      Lefschetz.bcProj f₀ k ≫ j₀ ≫ projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of k₀)) := by
    rw [← projectiveSpaceOverMap_snd N (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))),
      ← Category.assoc j, ← hgj, ← heg]
    simp only [Category.assoc]
  let iso1 : (Scheme.Modules.pullback e.hom).obj L₀ ≅
      (Scheme.Modules.pullback (Lefschetz.bcProj f₀ k)).obj L₀' :=
    (Scheme.Modules.pullback e.hom).mapIso α.symm ≪≫
    (Scheme.Modules.pullback e.hom).mapIso
      ((Scheme.Modules.pullbackComp j (projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of k)))).app
        (Stacks.AmpleProjectiveImmersion.twistingSheafAtUniverse.{u} N)) ≪≫
    (Scheme.Modules.pullbackComp e.hom (j ≫ projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of k)))).app
        (Stacks.AmpleProjectiveImmersion.twistingSheafAtUniverse.{u} N) ≪≫
    (Scheme.Modules.pullbackCongr hEq).app (Stacks.AmpleProjectiveImmersion.twistingSheafAtUniverse.{u} N) ≪≫
    ((Scheme.Modules.pullbackComp (Lefschetz.bcProj f₀ k)
      (j₀ ≫ projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of k₀)))).app
        (Stacks.AmpleProjectiveImmersion.twistingSheafAtUniverse.{u} N)).symm ≪≫
    (Scheme.Modules.pullback (Lefschetz.bcProj f₀ k)).mapIso
      ((Scheme.Modules.pullbackComp j₀ (projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of k₀)))).app
        (Stacks.AmpleProjectiveImmersion.twistingSheafAtUniverse.{u} N)).symm
  haveI hinvd : IsInvertibleModule X₀ (tensorPowModule X₀ L₀' (d : ℤ)) := inferInstance
  refine ⟨k₀, inferInstance, inferInstance, inferInstance, inferInstance, X₀, f₀, hNP, hint, hLN,
    hProp, hdim₀, L₀', hinv, hva, hinvd, e, he, ⟨?_⟩⟩
  exact Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso e.hom L₀ d ≪≫
    Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso _ _ _ iso1 d ≪≫
    (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso (Lefschetz.bcProj f₀ k) L₀' d).symm

end KLOS.Ji

end
