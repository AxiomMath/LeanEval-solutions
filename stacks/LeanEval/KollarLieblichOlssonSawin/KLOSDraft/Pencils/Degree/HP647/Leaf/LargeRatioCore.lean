module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.LargeRatioGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.LargeRatioAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import StacksFrontier.AlgebraicGeometry.Duality.Lichtenbaum.VarietyTopCohomology

set_option maxSynthPendingDepth 3

/-!
# The dimension of the image of `X ∖ Z` in `ℙ(V_n)` (Stacks 0FD5)

If `V_n ⊆ Γ(X, ℒ^n)` (sections vanishing on `Z`) gives an immersion of `X ∖ Z` into `ℙ^N_k`, then
the ratios of a basis generate a subfield of `K(X)` of transcendence degree `≥ dim X`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open TopologicalSpace
open Stacks.Ample Stacks.ProjectiveFromSections Stacks.SectionsVanishingOnSubscheme

universe u

namespace KLOS.HP647.Leaf

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive
attribute [local instance] Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj

section

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  (I : X.IdealSheafData) {L : X.Modules} [IsInvertibleModule X L] {m : ℤ} {N : ℕ}
  (b : Module.Basis (Fin (N + 1)) k (vanishingSections k f I L m))
  (h : GeneratesOffSupport k f I L m)

/-- The structure map `k → Γ(X, V)`. -/
def baseMapOn (V : X.Opens) : k →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)

/-- The ring map `k[Y_j : j ≠ i] → Γ(X, V)` sending `Y_j` to the ratio `b_j / b_i`. -/
def ratioMapOn (i : Fin (N + 1)) (V : X.Opens)
    (hV : V ≤ nvCover (basisSection k f b) i) :
    MvPolynomial {j : Fin (N + 1) // j ≠ i} k →+* Γ(X, V) :=
  MvPolynomial.eval₂Hom (baseMapOn k f V)
    (fun j => Stacks.ProjectiveFromSections.resO hV (ratio (basisSection k f b) i j.1))

theorem comap_ratioMapOn_injective
    (himm : IsImmersion (toProjectiveSpaceOverOffSupport k f b h)) (i : Fin (N + 1))
    (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ openComplement I)
    (hVi : V ≤ nvCover (basisSection k f b) i) :
    Function.Injective (PrimeSpectrum.comap (ratioMapOn k f I b i V hVi)) := by
  classical
  set U := openComplement I with hU
  have hsU := generatesStalks_restrictedBasisSection k f I b h
  have himm' : IsImmersion (toProjectiveSpaceOver (restrictedBasisSection k f I b) hsU
      (U.ι ≫ f)) := by
    rw [← toProjectiveSpaceOverOffSupport_eq k f I b h]
    exact himm
  have hVr : V ≤ U.ι.opensRange := by
    rw [Scheme.Opens.opensRange_ι]; exact hVU
  have hV' : IsAffineOpen (U.ι ⁻¹ᵁ V) := hV.preimage_of_isOpenImmersion U.ι hVr
  have hV'i : U.ι ⁻¹ᵁ V ≤ nvCover (restrictedBasisSection k f I b) i := by
    intro x hx
    exact (nvOpen_restrictSection I (basisSection k f b i)).ge (hVi hx)
  have hinjU := comap_chartPullback_injective (restrictedBasisSection k f I b) hsU (U.ι ≫ f)
    himm' i (U.ι ⁻¹ᵁ V) hV' hV'i
  set V' := U.ι ⁻¹ᵁ V with hV'def
  let lam : Γ(X, V) →+* Γ(U, V') := (U.ι.appLE V V' le_rfl).hom
  have hlam : Function.Bijective lam := by
    haveI : IsIso (U.ι.app V) := Scheme.Hom.isIso_app U.ι V hVr
    have e1 : U.ι.appLE V V' le_rfl = U.ι.app V := by
      rw [Scheme.Hom.appLE]
      have : (homOfLE (le_refl V')).op = 𝟙 _ := rfl
      rw [this, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    have := ConcreteCategory.bijective_of_isIso (U.ι.app V)
    simpa only [lam, e1] using this
  have hcomp : lam.comp (ratioMapOn k f I b i V hVi) =
      (U.toScheme.presheaf.map (homOfLE hV'i).op).hom.comp
        (Stacks.ProjectiveSpaceChartRatio.chartPullback (restrictedBasisSection k f I b) hsU (U.ι ≫ f) i) := by
    rw [Stacks.ProjectiveSpaceChartRatio.chartPullback_eq]
    apply MvPolynomial.ringHom_ext
    · intro r
      set z := (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r with hz
      have e1 := ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_comp_appLE U.ι f (⊤ : (Spec (CommRingCat.of k)).Opens) V V' le_top le_rfl) z
      have e2 := ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_map (U.ι ≫ f) (le_top : nvCover (restrictedBasisSection k f I b) i ≤ _)
          (homOfLE hV'i).op) z
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, ratioMapOn, baseMapOn,
        Stacks.ProjectiveSpaceChartRatio.chartBaseHom]
      exact e1.trans e2.symm
    · intro j
      have hWV : V' ≤ U.ι ⁻¹ᵁ nvCover (basisSection k f b) i := fun x hx => hVi hx
      have hr := Stacks.RatioPullback.resO_ratio_pullbackGlobalSections U.ι (tensorPowModule X L m)
        (basisSection k f b) i j.1 hV'i hWV
      have h2 : lam (Stacks.ProjectiveFromSections.resO hVi (ratio (basisSection k f b) i j.1)) =
          U.ι.appLE (nvCover (basisSection k f b) i) V' hWV (ratio (basisSection k f b) i j.1) := by
        have := ConcreteCategory.congr_hom
          (Scheme.Hom.map_appLE U.ι (le_refl (U.ι ⁻¹ᵁ V)) (homOfLE hVi).op)
          (ratio (basisSection k f b) i j.1)
        exact this
      simp only [RingHom.comp_apply, ratioMapOn, MvPolynomial.eval₂Hom_X']
      exact h2.trans hr.symm
  rw [← hcomp, PrimeSpectrum.comap_comp] at hinjU
  let e := RingEquiv.ofBijective lam hlam
  have hs : Function.Surjective (PrimeSpectrum.comap lam) := by
    intro x
    refine ⟨PrimeSpectrum.comap e.symm.toRingHom x, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply]
    have : e.symm.toRingHom.comp lam = RingHom.id _ := by
      ext x; exact e.symm_apply_apply x
    rw [this]; rfl
  intro x y hxy
  obtain ⟨x', rfl⟩ := hs x
  obtain ⟨y', rfl⟩ := hs y
  rw [hinjU hxy]

/-- **Image dimension from the immersion of `X ∖ Z`** (Stacks 0FD5): if the basis `b` of `V_n` gives an
immersion of the open complement into `ℙ^N_k`, then the ratios `b_j / b_i` (at a chart `i`
containing the generic point) generate a subfield of `K(X)` of transcendence degree `≥ 2` whenever
`dim X ≥ 2`. -/
theorem exists_two_le_trdeg_ratios [IsIntegral X] [LocallyOfFiniteType f]
    [Algebra k X.functionField]
    (hcompat : ∀ c : k, X.germToFunctionField ⊤ (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      f.appTop) c) = algebraMap k X.functionField c)
    (hdim : 2 ≤ topologicalKrullDim X)
    (himm : IsImmersion (toProjectiveSpaceOverOffSupport k f b h))
    (hη : genericPoint X ∈ openComplement I) :
    ∃ i : Fin (N + 1), ∃ hη' : genericPoint X ∈ nvCover (basisSection k f b) i,
      2 ≤ Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun j : Fin (N + 1) =>
        X.presheaf.germ (nvCover (basisSection k f b) i) (genericPoint X) hη'
          (ratio (basisSection k f b) i j) : Set X.functionField)) := by
  classical
  obtain ⟨i, hηi⟩ := exists_mem_nvCover_basisSection k f b h hη
  refine ⟨i, hηi, ?_⟩
  set W : X.Opens := nvCover (basisSection k f b) i ⊓ openComplement I with hW
  have hηW : genericPoint X ∈ W := ⟨hηi, hη⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show genericPoint X ∈ (W : Set X) from hηW) W.isOpen
  have hVi : V ≤ nvCover (basisSection k f b) i := fun x hx => (hVW hx).1
  have hVU : V ≤ openComplement I := fun x hx => (hVW hx).2
  letI : Algebra k Γ(X, V) := (baseMapOn k f V).toAlgebra
  let ι : Γ(X, V) →ₐ[k] X.functionField :=
    { (X.presheaf.germ V (genericPoint X) hηV).hom with
      commutes' := fun r => by
        have := hcompat r
        rw [← this]
        exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (le_top : V ≤ ⊤)) (genericPoint X)
          hηV _ }
  have hιinj : Function.Injective ι := germ_injective_of_isIntegral X (genericPoint X) hηV
  let ψ : MvPolynomial {j : Fin (N + 1) // j ≠ i} k →ₐ[k] Γ(X, V) :=
    MvPolynomial.aeval (fun j => Stacks.ProjectiveFromSections.resO hVi
      (ratio (basisSection k f b) i j.1))
  have hψ : (ψ : MvPolynomial {j : Fin (N + 1) // j ≠ i} k →+* Γ(X, V)) =
      ratioMapOn k f I b i V hVi := rfl
  have hA : 2 ≤ ringKrullDim Γ(X, V) := by
    haveI : Nonempty (Scheme.Opens.toScheme (X := X) V) := ⟨⟨genericPoint X, hηV⟩⟩
    haveI : IrreducibleSpace X := inferInstance
    have h1 := Stacks.Duality.Lichtenbaum.topologicalKrullDim_eq_of_isOpenImmersion k
      (Scheme.Opens.ι (X := X) V) f
    have h3 : topologicalKrullDim (V : Set X) = ringKrullDim Γ(X, V) := by
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph
    rw [← h3]
    refine le_of_le_of_eq hdim ?_
    exact h1
  refine two_le_trdeg_of_injective_comap ι hιinj hA ψ ?_ _ ?_
  · rw [hψ]
    exact comap_ratioMapOn_injective k f I b h himm i V hV hVU hVi
  · intro j
    have hj := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVi) (genericPoint X) hηV
      (ratio (basisSection k f b) i j.1)
    have h2 : ι (ψ (MvPolynomial.X j)) = (X.presheaf.germ V (genericPoint X) hηV).hom
        (Stacks.ProjectiveFromSections.resO hVi (ratio (basisSection k f b) i j.1)) := by
      simp [ψ, ι]
    rw [h2]
    refine IntermediateField.subset_adjoin k _ ⟨j.1, ?_⟩
    exact hj.symm

end

end KLOS.HP647.Leaf

end
