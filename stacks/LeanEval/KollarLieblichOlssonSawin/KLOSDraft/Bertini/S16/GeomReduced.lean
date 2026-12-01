module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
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
# Bertini for geometric reducedness

Section 16 of the Bertini chain: for `X` proper over `k` of characteristic `0`, a closed subscheme
`W`, and finitely many geometrically reduced closed subschemes `Z i`, a general section vanishing
on `W` cuts each `Z i` in a geometrically reduced scheme once the degree `n` of `L^n` is large.

## Main results
* `KLOS.Bertini.S16.geomReduced_general_at` : the local statement at a given degree, assuming the
  vanishing sections generate off the support of `W` and give immersions to projective space.
* `KLOS.Bertini.S16.exists_geomReduced_general` : there is `n₀` such that for all `n ≥ n₀`, a
  general section of `vanishingSections k f W L n` has geometrically reduced intersection with
  every `Z i`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme Stacks.ProjectiveFromSections KLOS.Bertini

universe u

namespace KLOS.Bertini.S16

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

theorem geomReduced_general_at [Infinite k] [IsProper f] (W Z : X.IdealSheafData)
    (hZred : GeometricallyReduced (Z.subschemeι ≫ f)) (n : ℤ)
    (h : GeneratesOffSupport k f W L n)
    (himm : ∀ (N : ℕ) (b : Module.Basis (Fin (N + 1)) k (vanishingSections k f W L n)),
      IsImmersion (toProjectiveSpaceOfVanishingSections k f b h))
    [FiniteDimensional k (vanishingSections k f W L n)] :
    IsGeneral (k := k) (V := vanishingSections k f W L n) (fun s =>
      GeometricallyReduced (offBaseHom f
        (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)) W)) := by
  classical
  by_cases hV0 : Module.finrank k (vanishingSections k f W L n) = 0
  · refine isGeneral_true _ fun s => ?_
    have : Subsingleton (vanishingSections k f W L n) := Module.finrank_zero_iff.1 hV0
    obtain rfl : s = 0 := Subsingleton.elim _ _
    haveI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (tensorPowModule X L n) 1 :=
      flf_one _
    have h0 : zeroSchemeOfSection X (tensorPowModule X L n) (sec (0 : vanishingSections k f W L n))
        = ⊥ := zeroScheme_zero_eq_bot _ 1
    rw [h0, sup_bot_eq]
    exact geometricallyReduced_comp_isOpenImmersion _ _
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hV0
  set V := vanishingSections k f W L n with hVdef
  let b : Module.Basis (Fin (N + 1)) k V := (Module.finBasis k V).reindex (finCongr hN)
  haveI hinvM := isInvertible_of_module (tensorPowModule X L n)
  -- the restricted situation on `U = X ∖ W`
  set U : X.Opens := openOff W with hUdef
  set j : U.toScheme ⟶ X := U.ι with hjdef
  set c : Fin (N + 1) → Γ(restrictedPow W (L := L) (m := n), ⊤) := restrictedBasisSection k f W b
    with hcdef
  have hc : GeneratesStalks c := generatesStalks_restrictedBasisSection k f W b h
  have hνc : IsImmersion (toProjectiveSpaceOver c hc (j ≫ f)) := by
    have := himm N b
    rw [toProjectiveSpaceOfVanishingSections_eq k f W b h,
      AlgebraicGeometry.isImmersion_toProjectiveSpaceOfModule_iff] at this
    exact this
  haveI hinvMj : AlgebraicGeometry.SheafOfModules.IsInvertible U.toScheme.sheaf.obj U.toScheme.ringCatSheaf.property
      (restrictedPow W (L := L) (m := n)) :=
    Stacks.Chow.GenuineChern.isInvertible_pullback U.ι _
  set A : U.toScheme.IdealSheafData := Z.comap j with hAdef
  set ιY : A.subscheme ⟶ U.toScheme := A.subschemeι with hιYdef
  haveI hinvMY : AlgebraicGeometry.SheafOfModules.IsInvertible A.subscheme.sheaf.obj
      A.subscheme.ringCatSheaf.property ((Scheme.Modules.pullback ιY).obj
        (restrictedPow W (L := L) (m := n))) :=
    Stacks.Chow.GenuineChern.isInvertible_pullback ιY _
  haveI hinvMY' : IsInvertibleModule A.subscheme ((Scheme.Modules.pullback ιY).obj
        (restrictedPow W (L := L) (m := n))) := hinvMY
  set cY : Fin (N + 1) → Γ((Scheme.Modules.pullback ιY).obj (restrictedPow W (L := L) (m := n)), ⊤)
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
  haveI : GeometricallyReduced fY := by
    obtain ⟨e, he⟩ := exists_iso_comap_open Z U
    haveI := hZred
    haveI : GeometricallyReduced ((Z.subschemeι ⁻¹ᵁ U).ι ≫ Z.subschemeι ≫ f) :=
      geometricallyReduced_comp_isOpenImmersion _ _
    have : fY = e.hom ≫ (Z.subschemeι ⁻¹ᵁ U).ι ≫ Z.subschemeι ≫ f := by
      have h2 : ιY ≫ j = e.hom ≫ (Z.subschemeι ⁻¹ᵁ U).ι ≫ Z.subschemeι := he.symm
      calc fY = (ιY ≫ j) ≫ f := by rw [hfY, Category.assoc]
        _ = _ := by rw [h2]; simp only [Category.assoc]
    rw [this]
    exact ⟨MorphismProperty.RespectsIso.precomp (geometrically AlgebraicGeometry.IsReduced) e.hom _
      ‹GeometricallyReduced ((Z.subschemeι ⁻¹ᵁ U).ι ≫ Z.subschemeι ≫ f)›.geometrically_isReduced⟩
  haveI : IsImmersion (toProjectiveSpaceOver cY hcY fY) := hνY
  obtain ⟨U', hU'open, hU'ne, hU'⟩ := bertini_geometricallyReduced fY cY hcY
  refine (isGeneral_of_zariskiOpen_equiv b.equivFun hU'open hU'ne).mono fun s hs => ?_
  obtain ⟨-, hGR, -⟩ := hU' (b.equivFun s) hs
  have hsec : hyperplaneSection fY cY (b.equivFun s) =
      pullbackGlobalSections ιY _ (restrictSection W (vanishingFamily k f W L n s)) := by
    rw [restrictSection_vanishingFamily_eq_sum_repr b s, map_sum]
    unfold KLOS.hyperplaneSection
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul]
    have h1 := RingHom.congr_fun
      (Stacks.ProjectiveSpaceChartRatio.baseRingHom_comp ιY (j ≫ f)) (b.repr s l)
    simp only [RingHom.comp_apply] at h1
    rw [h1]
    rfl
  have hGR' : GeometricallyReduced ((zeroSchemeOfSection A.subscheme
      ((Scheme.Modules.pullback ιY).obj (restrictedPow W (L := L) (m := n)))
      (pullbackGlobalSections ιY _ (restrictSection W (vanishingFamily k f W L n s)))).subschemeι ≫ fY) := by
    rw [← hsec]; exact hGR
  haveI := flf_one (tensorPowModule X L n)
  obtain ⟨e, he⟩ := exists_iso_offBase_zero W Z (tensorPowModule X L n) 1 (sec s)
  have heq : offBaseHom f (Z ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)) W =
      e.hom ≫ ((zeroSchemeOfSection A.subscheme
      ((Scheme.Modules.pullback ιY).obj (restrictedPow W (L := L) (m := n)))
      (pullbackGlobalSections ιY _ (restrictSection W (vanishingFamily k f W L n s)))).subschemeι ≫ fY) := by
    have := congrArg (· ≫ f) he
    simp only [offBaseHom, hfY]
    have h3 := this.symm
    simp only [Category.assoc] at h3
    exact h3
  rw [heq]
  exact ⟨MorphismProperty.RespectsIso.precomp (geometrically AlgebraicGeometry.IsReduced) e.hom _
    hGR'.geometrically_isReduced⟩

theorem exists_geomReduced_general [CharZero k] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (W : X.IdealSheafData) {r : ℕ} (Z : Fin r → X.IdealSheafData)
    (hZred : ∀ i, GeometricallyReduced ((Z i).subschemeι ≫ f)) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ [FiniteDimensional k (vanishingSections k f W L n)],
      IsGeneral (k := k) (V := vanishingSections k f W L n)
        (fun s => ∀ i, GeometricallyReduced (offBaseHom f
          (Z i ⊔ zeroSchemeOfSection X (tensorPowModule X L n) (sec s)) W)) := by
  haveI : Infinite k := CharZero.infinite k
  obtain ⟨n₀, hn₀⟩ := exists_bound_generatesOffSupport_and_isImmersion k f W
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).2 hL)
  refine ⟨n₀, fun n hn _ => ?_⟩
  obtain ⟨h, himm⟩ := hn₀ n hn
  exact IsGeneral.forall_finite fun i =>
    geomReduced_general_at f W (Z i) (hZred i) n h (fun N b => (himm N b).1)

end KLOS.Bertini.S16

end
