module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.GeomAlgClosure
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Generation.FreshPair.GeomIrrLeaf
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Reduced
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Open
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Transfer
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Inst
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Geometric irreducibility of a general hyperplane section off `W` (for `bertini_geomIrred_offBase`)

Sub-lemmas of `Scheme.lean`: the open-immersion
stability of geometric irreducibility, and the transfer to `Z(s) ∖ W` (copy of
`S16.geomReduced_general_at` with `Z = ⊥`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme Stacks.ProjectiveFromSections KLOS.Bertini KLOS.Bertini.S16

universe u

namespace KLOS.FreshPair

theorem geometricallyIrreducible_comp_isOpenImmersion {k : Type u} [Field k] {A B : Scheme.{u}}
    (j : A ⟶ B) [IsOpenImmersion j] [Nonempty A] (g : B ⟶ Spec (.of k))
    [GeometricallyIrreducible g] : GeometricallyIrreducible (j ≫ g) := by
  classical
  let K := AlgebraicClosure k
  refine KLOS.Bertini.Step.geometricallyIrreducible_of_irreducibleSpace_algClosure k (j ≫ g) K ?_
  have h : IrreducibleSpace ↥(pullback g (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _
      (IsPullback.of_hasPullback g (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  let i := pullback.map (j ≫ g) (Spec.map (CommRingCat.ofHom (algebraMap k K))) g
    (Spec.map (CommRingCat.ofHom (algebraMap k K))) j (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : IsOpenImmersion i := by dsimp [i]; infer_instance
  haveI : Nonempty ↥(pullback (j ≫ g) (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
    exact ⟨Classical.choose ((pullback.fst (j ≫ g) (Spec.map (CommRingCat.ofHom (algebraMap k K)))).surjective
      (Nonempty.some (inferInstance : Nonempty A)))⟩
  exact i.isOpenEmbedding.irreducibleSpace

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {L' : X.Modules} [IsInvertibleModule X L']

theorem geomIrred_general_at [CharZero k] [IsProper f] [GeometricallyIrreducible f] [IsIntegral X]
    (W : X.IdealSheafData) [Nonempty (openOff W)]
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim
      ((⊥ : X.IdealSheafData).comap (openOff W).ι).subscheme) (n : ℤ)
    (h : GeneratesOffSupport k f W L' n)
    (himm : ∀ (N : ℕ) (b : Module.Basis (Fin (N + 1)) k (vanishingSections k f W L' n)),
      IsImmersion (toProjectiveSpaceOfVanishingSections k f b h))
    [FiniteDimensional k (vanishingSections k f W L' n)] :
    IsGeneral (k := k) (V := vanishingSections k f W L' n) (fun s =>
      GeometricallyIrreducible (offBaseHom f
        ((⊥ : X.IdealSheafData) ⊔ zeroSchemeOfSection X (tensorPowModule X L' n) (Bertini.sec s)) W)) := by
  classical
  by_cases hV0 : Module.finrank k (vanishingSections k f W L' n) = 0
  · refine isGeneral_true _ fun s => ?_
    have : Subsingleton (vanishingSections k f W L' n) := Module.finrank_zero_iff.1 hV0
    obtain rfl : s = 0 := Subsingleton.elim _ _
    haveI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (tensorPowModule X L' n) 1 :=
      flf_one _
    have h0 : zeroSchemeOfSection X (tensorPowModule X L' n) (Bertini.sec (0 : vanishingSections k f W L' n))
        = ⊥ := zeroScheme_zero_eq_bot _ 1
    rw [h0, sup_bot_eq]
    haveI : GeometricallyIrreducible ((asIso (⊥ : X.IdealSheafData).subschemeι).hom ≫ f) :=
      inferInstance
    haveI : Nonempty ↑((⊥ : X.IdealSheafData).subschemeι ⁻¹ᵁ (openOff W)) := by
      obtain ⟨x⟩ := (inferInstance : Nonempty (openOff W))
      obtain ⟨y, hy⟩ := (⊥ : X.IdealSheafData).subschemeι.surjective x.1
      exact ⟨⟨y, by simpa [hy] using x.2⟩⟩
    exact geometricallyIrreducible_comp_isOpenImmersion _ _
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hV0
  set V := vanishingSections k f W L' n with hVdef
  let b : Module.Basis (Fin (N + 1)) k V := (Module.finBasis k V).reindex (finCongr hN)
  haveI hinvM := isInvertible_of_module (tensorPowModule X L' n)
  -- the restricted situation on `U = X ∖ W`
  set U : X.Opens := openOff W with hUdef
  set j : U.toScheme ⟶ X := U.ι with hjdef
  set c : Fin (N + 1) → Γ(restrictedPow W (L := L') (m := n), ⊤) := restrictedBasisSection k f W b
    with hcdef
  have hc : GeneratesStalks c := generatesStalks_restrictedBasisSection k f W b h
  have hνc : IsImmersion (toProjectiveSpaceOver c hc (j ≫ f)) := by
    have := himm N b
    rw [toProjectiveSpaceOfVanishingSections_eq k f W b h,
      AlgebraicGeometry.isImmersion_toProjectiveSpaceOfModule_iff] at this
    exact this
  haveI hinvMj : AlgebraicGeometry.SheafOfModules.IsInvertible U.toScheme.sheaf.obj U.toScheme.ringCatSheaf.property
      (restrictedPow W (L := L') (m := n)) :=
    Stacks.Chow.GenuineChern.isInvertible_pullback U.ι _
  set A : U.toScheme.IdealSheafData := (⊥ : X.IdealSheafData).comap j with hAdef
  set ιY : A.subscheme ⟶ U.toScheme := A.subschemeι with hιYdef
  haveI hinvMY : AlgebraicGeometry.SheafOfModules.IsInvertible A.subscheme.sheaf.obj
      A.subscheme.ringCatSheaf.property ((Scheme.Modules.pullback ιY).obj
        (restrictedPow W (L := L') (m := n))) :=
    Stacks.Chow.GenuineChern.isInvertible_pullback ιY _
  haveI hinvMY' : IsInvertibleModule A.subscheme ((Scheme.Modules.pullback ιY).obj
        (restrictedPow W (L := L') (m := n))) := hinvMY
  set cY : Fin (N + 1) → Γ((Scheme.Modules.pullback ιY).obj (restrictedPow W (L := L') (m := n)), ⊤)
    := fun i => pullbackGlobalSections ιY _ (c i) with hcYdef
  have hcY : GeneratesStalks cY := by
    refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun y => ?_
    obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks c hc (ιY.base y)
    refine ⟨i, ?_⟩
    rw [show nvCover cY i = ιY ⁻¹ᵁ nvCover c i from
      Stacks.RatioPullback.nvOpen_pullbackGlobalSections _ _ (c i)]
    exact hi
  have hνY : IsImmersion (toProjectiveSpaceOver cY hcY (ιY ≫ j ≫ f)) := by
    rw [← comp_toProjectiveSpaceOver_self ιY c hc (j ≫ f) hcY]
    infer_instance
  -- the structure morphism of `Y`
  set fY : A.subscheme ⟶ Spec (.of k) := ιY ≫ j ≫ f with hfY
  haveI : LocallyOfFiniteType fY := inferInstance
  haveI : QuasiCompact fY := by
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    haveI : QuasiCompact j := inferInstance
    exact inferInstance
  haveI : GeometricallyIrreducible fY := by
    obtain ⟨e, he⟩ := exists_iso_comap_open (⊥ : X.IdealSheafData) U
    haveI : GeometricallyIrreducible ((asIso (⊥ : X.IdealSheafData).subschemeι).hom ≫ f) :=
      inferInstance
    haveI : Nonempty ↑((⊥ : X.IdealSheafData).subschemeι ⁻¹ᵁ U) := by
      obtain ⟨x⟩ := (inferInstance : Nonempty (openOff W))
      obtain ⟨y, hy⟩ := (⊥ : X.IdealSheafData).subschemeι.surjective x.1
      exact ⟨⟨y, by simpa [hy] using x.2⟩⟩
    haveI : GeometricallyIrreducible (((⊥ : X.IdealSheafData).subschemeι ⁻¹ᵁ U).ι ≫ (⊥ : X.IdealSheafData).subschemeι ≫ f) :=
      geometricallyIrreducible_comp_isOpenImmersion _ _
    have : fY = e.hom ≫ ((⊥ : X.IdealSheafData).subschemeι ⁻¹ᵁ U).ι ≫ (⊥ : X.IdealSheafData).subschemeι ≫ f := by
      have h2 : ιY ≫ j = e.hom ≫ ((⊥ : X.IdealSheafData).subschemeι ⁻¹ᵁ U).ι ≫ (⊥ : X.IdealSheafData).subschemeι := he.symm
      calc fY = (ιY ≫ j) ≫ f := by rw [hfY, Category.assoc]
        _ = _ := by rw [h2]; simp only [Category.assoc]
    rw [this]
    infer_instance
  haveI : IsImmersion (toProjectiveSpaceOver cY hcY fY) := hνY
  haveI : IsIntegral A.subscheme := by
    obtain ⟨e, -⟩ := exists_iso_comap_open (⊥ : X.IdealSheafData) U
    haveI : Nonempty ↑((⊥ : X.IdealSheafData).subschemeι ⁻¹ᵁ U) := by
      obtain ⟨x⟩ := (inferInstance : Nonempty (openOff W))
      obtain ⟨y, hy⟩ := (⊥ : X.IdealSheafData).subschemeι.surjective x.1
      exact ⟨⟨y, by simpa [hy] using x.2⟩⟩
    haveI : Nonempty (⊥ : X.IdealSheafData).subscheme :=
      ⟨((⊥ : X.IdealSheafData).subschemeι ⁻¹ᵁ U).ι (Classical.arbitrary _)⟩
    haveI : IsIntegral (⊥ : X.IdealSheafData).subscheme :=
      isIntegral_of_isOpenImmersion (⊥ : X.IdealSheafData).subschemeι
    haveI : IsIntegral ↑((⊥ : X.IdealSheafData).subschemeι ⁻¹ᵁ U) :=
      isIntegral_of_isOpenImmersion ((⊥ : X.IdealSheafData).subschemeι ⁻¹ᵁ U).ι
    haveI : Nonempty A.subscheme := ⟨e.inv (Classical.arbitrary _)⟩
    exact isIntegral_of_isOpenImmersion e.hom
  have hgen := bertini_geometricallyIrreducible_general fY cY hcY hdim
  refine (isGeneral_comap_surjective b.equivFun.toLinearMap b.equivFun.surjective hgen).mono
    fun s hGR => ?_
  have hsec : hyperplaneSection fY cY (b.equivFun s) =
      pullbackGlobalSections ιY _ (restrictSection W (vanishingFamily k f W L' n s)) := by
    rw [restrictSection_vanishingFamily_eq_sum_repr b s, map_sum]
    unfold KLOS.hyperplaneSection
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul]
    have h1 := RingHom.congr_fun
      (Stacks.ProjectiveSpaceChartRatio.baseRingHom_comp ιY (j ≫ f)) (b.repr s l)
    simp only [RingHom.comp_apply] at h1
    rw [h1]
    rfl
  have hGR' : GeometricallyIrreducible ((zeroSchemeOfSection A.subscheme
      ((Scheme.Modules.pullback ιY).obj (restrictedPow W (L := L') (m := n)))
      (pullbackGlobalSections ιY _ (restrictSection W (vanishingFamily k f W L' n s)))).subschemeι ≫ fY) := by
    rw [← hsec]; exact hGR
  haveI := flf_one (tensorPowModule X L' n)
  obtain ⟨e, he⟩ := exists_iso_offBase_zero W (⊥ : X.IdealSheafData) (tensorPowModule X L' n) 1 (Bertini.sec s)
  have heq : offBaseHom f ((⊥ : X.IdealSheafData) ⊔ zeroSchemeOfSection X (tensorPowModule X L' n) (Bertini.sec s)) W =
      e.hom ≫ ((zeroSchemeOfSection A.subscheme
      ((Scheme.Modules.pullback ιY).obj (restrictedPow W (L := L') (m := n)))
      (pullbackGlobalSections ιY _ (restrictSection W (vanishingFamily k f W L' n s)))).subschemeι ≫ fY) := by
    have := congrArg (· ≫ f) he
    simp only [offBaseHom, hfY]
    have h3 := this.symm
    simp only [Category.assoc] at h3
    exact h3
  rw [heq]
  exact ⟨MorphismProperty.RespectsIso.precomp (geometrically (fun x : Scheme => IrreducibleSpace ↥x)) e.hom _
    hGR'.geometrically_irreducibleSpace⟩


end KLOS.FreshPair

end
