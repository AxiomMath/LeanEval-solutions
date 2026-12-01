module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Open
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Inst
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.IrrModel.Helpers
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.AlgebraicGeometry.Duality.Lichtenbaum.VarietyTopCohomology

set_option maxSynthPendingDepth 3

/-!
# The affine-chart data of the situation `Z ∖ W ⟶ ℙ(V_n(W))` (Bertini 10.1.16(1))

`setup_data`: the integral scheme `T = (Z ∩ (X ∖ W))` over `k` with the invertible module
`𝓛ⁿ|_T`, the generating family given by a basis of `V_n(W)`, whose morphism to `ℙᴺ_k` is an
immersion (Stacks 0FD5), a homeomorphism from the set `Z ∖ W ⊆ X` onto `T`, the dimension bound,
and the compatibility of hyperplane sections with zero loci of members of `V_n(W)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme Stacks.ProjectiveFromSections KLOS.Bertini

universe u

namespace KLOS.Bertini.S16.IrrModel

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

/-- The set `Z ∖ W ⊆ X` is homeomorphic to the open subscheme `Z ∩ (X ∖ W)` of `Z`. -/
theorem exists_homeo_diff (W Z : X.IdealSheafData) :
    ∃ e : ((Z.support : Set X) \ (W.support : Set X) : Set X) ≃ₜ
        ↑(Z.subschemeι ⁻¹ᵁ (openOff W)),
      ∀ x, ((Z.subschemeι ⁻¹ᵁ (openOff W)).ι ≫ Z.subschemeι).base (e x) = x.1 := by
  set V := Z.subschemeι ⁻¹ᵁ (openOff W) with hV
  set q := V.ι ≫ Z.subschemeι with hq
  haveI : IsImmersion q := inferInstance
  have hemb : Topology.IsEmbedding q := q.isEmbedding
  have hrange : Set.range q = ((Z.support : Set X) \ (W.support : Set X) : Set X) := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨?_, v.2⟩
      have h1 : q v ∈ Set.range Z.subschemeι.base := ⟨V.ι.base v, rfl⟩
      simpa using h1
    · rintro ⟨hy1, hy2⟩
      have hr : y ∈ Set.range Z.subschemeι.base := by simpa using hy1
      obtain ⟨z, rfl⟩ := hr
      exact ⟨⟨z, hy2⟩, rfl⟩
  refine ⟨((hemb.toHomeomorph.trans (Homeomorph.setCongr hrange))).symm, fun x => ?_⟩
  simp
  set z := (Homeomorph.setCongr hrange).symm x with hz
  calc q (hemb.toHomeomorph.symm z) = (hemb.toHomeomorph (hemb.toHomeomorph.symm z)).1 := rfl
    _ = z.1 := by rw [Homeomorph.apply_symm_apply]
    _ = x.1 := rfl

/-- A nonempty open of an integral scheme of finite type over `k` has the same dimension. -/
theorem two_le_dim_offBase [IsProper f] (W Z : X.IdealSheafData)
    (hZint : IsIntegral Z.subscheme)
    (hZdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Z.subscheme)
    (hZW : ¬ ((Z.support : Set X) ⊆ W.support)) :
    (2 : WithBot ℕ∞) ≤ topologicalKrullDim ↑(Z.subschemeι ⁻¹ᵁ (openOff W)) := by
  obtain ⟨x, hxZ, hxW⟩ := Set.not_subset.1 hZW
  haveI : Nonempty ↑(Z.subschemeι ⁻¹ᵁ (openOff W)) := by
    have hr : x ∈ Set.range Z.subschemeι.base := by
      simpa using hxZ
    obtain ⟨z, rfl⟩ := hr
    exact ⟨⟨z, hxW⟩⟩
  haveI : LocallyOfFiniteType (Z.subschemeι ≫ f) := inferInstance
  rw [← Stacks.Duality.Lichtenbaum.topologicalKrullDim_eq_of_isOpenImmersion k
    (Z.subschemeι ⁻¹ᵁ (openOff W)).ι (Z.subschemeι ≫ f)]
  exact hZdim

theorem setup_data [IsProper f] (W Z : X.IdealSheafData)
    (hZint : IsIntegral Z.subscheme)
    (hZW : ¬ ((Z.support : Set X) ⊆ W.support)) (n : ℤ)
    (h : GeneratesOffSupport k f W L n) {N : ℕ}
    (b : Module.Basis (Fin (N + 1)) k (vanishingSections k f W L n))
    (himm : IsImmersion (toProjectiveSpaceOfVanishingSections k f b h)) :
    ∃ (T : Scheme.{u}) (g : T ⟶ Spec (.of k)) (_ : IsIntegral T) (_ : LocallyOfFiniteType g)
      (_ : QuasiCompact g) (M : T.Modules) (_ : IsInvertibleModule T M)
      (c : Fin (N + 1) → Γ(M, ⊤)) (hc : GeneratesStalks c)
      (_ : IsImmersion (toProjectiveSpaceOver c hc g))
      (e : ((Z.support : Set X) \ (W.support : Set X) : Set X) ≃ₜ T),
      topologicalKrullDim ↑(Z.subschemeι ⁻¹ᵁ (openOff W)) = topologicalKrullDim T ∧
      ∀ (s : vanishingSections k f W L n) (x : ((Z.support : Set X) \ (W.support : Set X) : Set X)),
        e x ∈ zeroLocus M (KLOS.hyperplaneSection g c (b.equivFun s)) ↔
          x.1 ∈ zeroLocus (tensorPowModule X L n) (sec s) := by
  classical
  haveI hinvM := isInvertible_of_module (tensorPowModule X L n)
  set U : X.Opens := openOff W with hUdef
  set j : U.toScheme ⟶ X := U.ι with hjdef
  set c : Fin (N + 1) → Γ(restrictedPow W (L := L) (m := n), ⊤) := restrictedBasisSection k f W b
    with hcdef
  have hc : GeneratesStalks c := generatesStalks_restrictedBasisSection k f W b h
  have hνc : IsImmersion (toProjectiveSpaceOver c hc (j ≫ f)) := by
    rw [toProjectiveSpaceOfVanishingSections_eq k f W b h,
      AlgebraicGeometry.isImmersion_toProjectiveSpaceOfModule_iff] at himm
    exact himm
  haveI hinvMj : AlgebraicGeometry.SheafOfModules.IsInvertible U.toScheme.sheaf.obj
      U.toScheme.ringCatSheaf.property (restrictedPow W (L := L) (m := n)) :=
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
  set fY : A.subscheme ⟶ Spec (.of k) := ιY ≫ j ≫ f with hfY
  haveI : LocallyOfFiniteType fY := inferInstance
  haveI : QuasiCompact fY := by
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    haveI : QuasiCompact j := inferInstance
    exact inferInstance
  obtain ⟨eA, heA⟩ := exists_iso_comap_open Z U
  obtain ⟨e1, he1⟩ := exists_homeo_diff W Z
  obtain ⟨x0, hx0Z, hx0W⟩ := Set.not_subset.1 hZW
  haveI : Nonempty ↑(Z.subschemeι ⁻¹ᵁ U) := by
    have hr : x0 ∈ Set.range Z.subschemeι.base := by simpa using hx0Z
    obtain ⟨z, rfl⟩ := hr
    exact ⟨⟨z, hx0W⟩⟩
  haveI : IsIntegral A.subscheme := by
    haveI : IsIntegral ↑(Z.subschemeι ⁻¹ᵁ U) := inferInstance
    haveI : Nonempty A.subscheme := ⟨eA.inv (Classical.arbitrary _)⟩
    exact isIntegral_of_isOpenImmersion eA.hom
  refine ⟨A.subscheme, fY, inferInstance, inferInstance, inferInstance, _, hinvMY', cY, hcY,
    hνY, e1.trans (Scheme.homeoOfIso eA.symm), ?_, ?_⟩
  · exact IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso eA.symm).isHomeomorph
  · intro s x
    have hsec : KLOS.hyperplaneSection fY cY (b.equivFun s) =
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
    have hpt : (ιY ≫ j).base (eA.inv.base (e1 x)) = x.1 := by
      have := congrArg (fun m => (eA.inv ≫ m).base (e1 x)) heA
      simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at this
      rw [he1 x] at this
      simpa using this.symm
    rw [hsec, zeroLocus_pullbackGlobalSections, zeroLocus_pullbackGlobalSections]
    have hpt' : j.base (ιY.base (eA.inv.base (e1 x))) = x.1 := hpt
    show j.base (ιY.base (eA.inv.base (e1 x))) ∈
      zeroLocus (tensorPowModule X L n) (vanishingFamily k f W L n s) ↔ _
    rw [hpt']
    rfl

end KLOS.Bertini.S16.IrrModel

end
