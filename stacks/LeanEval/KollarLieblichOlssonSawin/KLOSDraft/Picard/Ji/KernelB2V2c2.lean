module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2V2c1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelB2V2c2a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelZero
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SectionOrd

set_option maxSynthPendingDepth 3

/-!
# (C2) generic relation between `σ_j` and the pulled-back coordinates

`piota σ f : U ⟶ Proj k[x₀..x_m]` is `graphMap σ f` followed by the comparison isomorphism
`ℙᵐ_k ≅ Proj k[x]`.  We record (C1) the chart `D₊(x_j)` pulls back to the non-vanishing open of
`σ_j`, and (C2) the generic relation `σ_j = (x_j/x_a)(φ) · σ_a` in the generic stalk of `L`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji.V2

attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  [Stacks.Ample.IsInvertibleModule X L] {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤))

open Stacks.ProjectiveFromSections in
/-- (X-side) if `σ_j = r • σ_a` on an open `T` containing the generic point, then the same holds
for the generic values, with `r` replaced by its germ at the generic point. -/
theorem genVal_eq_smul_germ [IsIntegral X] [IsLocallyNoetherian X] (a j : Fin (m + 1))
    (T : X.Opens) (hT : genericPoint X ∈ T) (r : Γ(X, T))
    (h : resT T (σ j) = r • resT T (σ a)) :
    KLOS.Lsim.genVal L (σ j) = (X.presheaf.germ T (genericPoint X) hT r) •
      KLOS.Lsim.genVal L (σ a) := by
  have e1 : ∀ t : Γ(L, ⊤), (L.presheaf.germ T (genericPoint X) hT).hom (resT T t) =
      KLOS.Lsim.genVal L t := fun t =>
    L.presheaf.germ_res_apply (homOfLE le_top : T ⟶ ⊤) (genericPoint X) hT t
  have h1 := congrArg (L.presheaf.germ T (genericPoint X) hT).hom h
  rw [Stacks.ModuleStalk.germ_smul, e1, e1] at h1
  exact h1

open KLOS.Neron Stacks.ProjectiveFromSections Stacks.TwistPullbackPinned
  Stacks.SectionsToProjectiveSpace Stacks.AlgebraicGeometry.ProjPolyChart TopologicalSpace in
/-- (Function-field side) the rational function `x_j/x_a` pulled back by `φ` is the restriction of
the germ at the generic point of `X` of the ratio `σ_j/σ_a`. -/
theorem quot_eq_functionFieldEquiv_germ [IsIntegral X] [IsLocallyNoetherian X]
    [Nonempty (baseFreeOpen σ)] (a j : Fin (m + 1))
    (ha : (MvPolynomial.X a : MvPolynomial (Fin (m + 1)) k) ∉
      pt (piota σ f) (genericPoint (baseFreeOpen σ : Scheme.{u})))
    (hT : genericPoint X ∈ nvCover σ a) :
    quot (piota σ f) (MvPolynomial.X j) (MvPolynomial.X a)
        (MvPolynomial.isHomogeneous_X k j) (MvPolynomial.isHomogeneous_X k a) ha =
      Stacks.Chow.functionFieldEquiv_openImmersion (baseFreeOpen σ).ι
        (X.presheaf.germ (nvCover σ a) (genericPoint X) hT (ratio σ a j)) := by
  classical
  have hψ := Stacks.AlgebraicGeometry.ProjBaseChange.irrelevant_le_map_integralGradedHom k m
  set M := Proj.map (integralGradedHom k m) hψ with hM
  set U := baseFreeOpen σ with hUdef
  have hη : U.ι (genericPoint (U : Scheme.{u})) ∈ nvCover σ a :=
    (mem_nvCover_iff_notMem_pt (f := f) σ _ a).2 ha
  let s' : Fin (m + 1) → Γ((Scheme.Modules.pullback U.ι).obj L, ⊤) :=
    fun l => pullbackGlobalSections U.ι L (σ l)
  have hs := generatesStalks_baseFreeOpen σ
  have hφ : graphMap σ f = toProjectiveSpaceOver s' hs (U.ι ≫ f) := rfl
  have hgU : graphMap σ f ≫ projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) =
      piota σ f ≫ M := by
    rw [hM, ← pnE_hom_comp_toIntegral, piota, Category.assoc, ← Category.assoc (pnE k m).inv,
      Iso.inv_hom_id, Category.id_comp]
  have F1o : ∀ k', (nvCover s' k').ι ≫ graphMap σ f ≫
      projectiveSpaceOver.toIntegralAtUniverse m (Spec (.of k)) =
      toProjectiveSpaceAtUniverse (chartRatio s' k') (span_range_chartRatio s' k') := fun k' => by
    rw [hφ]
    exact ι_toProjectiveSpaceOver s' hs (U.ι ≫ f) k'
  have F1 : ∀ k', (nvCover s' k').ι ≫ (piota σ f ≫ M) =
      toProjectiveSpaceAtUniverse (chartRatio s' k') (span_range_chartRatio s' k') := fun k' => by
    rw [← hgU]; exact F1o k'
  have F2 : (piota σ f ≫ M) ⁻¹ᵁ KLOS.Ji.chartOpen m a = nvCover s' a := by
    rw [← hgU]
    exact Stacks.AmpleImmersionReduction.preimage_standardChart s' hs (graphMap σ f) F1o a
  have F3 := appLE_coordFrac_chart s' (piota σ f ≫ M) a j (F1 a)
  have F4 : nvCover s' a = U.ι ⁻¹ᵁ nvCover σ a :=
    Stacks.RatioPullback.nvOpen_pullbackGlobalSections U.ι L (σ a)
  have F5 : ratio s' a j = U.ι.appLE (nvCover σ a) (nvCover s' a) F4.le (ratio σ a j) := by
    have := Stacks.RatioPullback.resO_ratio_pullbackGlobalSections U.ι L σ a j
      (W := nvCover s' a) le_rfl F4.le
    refine Eq.trans ?_ this
    exact (Functor.map_id_apply _ _ _).symm
  set D := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)
    (MvPolynomial.X a : MvPolynomial (Fin (m + 1)) k) with hD
  have hMD : M ⁻¹ᵁ KLOS.Ji.chartOpen m a = D := by
    rw [hM, Proj.map_preimage_basicOpen, integralGradedHom_X]
  have hVD : nvCover s' a = piota σ f ⁻¹ᵁ D := by
    rw [← F2, Scheme.Hom.comp_preimage, hMD]
  have hV2 : nvCover s' a ≤ piota σ f ⁻¹ᵁ D := hVD.le
  have hDM : D ≤ M ⁻¹ᵁ KLOS.Ji.chartOpen m a := hMD.ge
  have hηV : genericPoint (U : Scheme.{u}) ∈ nvCover s' a := by rw [F4]; exact hη
  haveI : Nonempty (nvCover s' a) := ⟨⟨_, hηV⟩⟩
  haveI : Nonempty (nvCover σ a) := ⟨⟨_, hT⟩⟩
  have hbridge := appLE_projMap_ratioFn (k := k) a j hDM
  have step1 : quot (piota σ f) (MvPolynomial.X j) (MvPolynomial.X a)
        (MvPolynomial.isHomogeneous_X k j) (MvPolynomial.isHomogeneous_X k a) ha =
      U.toScheme.presheaf.germ (nvCover s' a) (genericPoint (U : Scheme.{u})) hηV
        ((piota σ f).appLE D (nvCover s' a) hV2
          (sec (MvPolynomial.isHomogeneous_X k j) (MvPolynomial.isHomogeneous_X k a))) := by
    rw [quot, stalkHom_frac]
    exact (U.toScheme.presheaf.germ_res_apply (homOfLE hV2) (genericPoint (U : Scheme.{u})) hηV _).symm
  have e3 : (piota σ f).appLE D (nvCover s' a) hV2
        (sec (MvPolynomial.isHomogeneous_X k j) (MvPolynomial.isHomogeneous_X k a)) =
      U.ι.appLE (nvCover σ a) (nvCover s' a) F4.le (ratio σ a j) := by
    rw [← hbridge]
    have := ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE (piota σ f) M (KLOS.Ji.chartOpen m a) D (nvCover s' a) hDM hV2)
      (KLOS.Ji.ratioFn m a j)
    rw [ConcreteCategory.comp_apply] at this
    rw [this]
    exact F3.trans F5
  rw [step1, e3, Stacks.Chow.functionFieldEquiv_openImmersion_eq_dominantFunctionFieldMap]
  exact (AlgebraicGeometry.dominantFunctionFieldMap_germToFunctionField_of_mem U.ι
    (genericPoint (U : Scheme.{u})) (nvCover σ a) hη (nvCover s' a) hηV F4.le (ratio σ a j)).symm

/-- **(C2)** the generic relation `σ_j = (x_j/x_a)(φ) · σ_a` in the generic stalk of `L`. -/
theorem genVal_eq_smul_quot [IsIntegral X] [IsLocallyNoetherian X]
    [Nonempty (baseFreeOpen σ)] (a j : Fin (m + 1))
    (ha : (MvPolynomial.X a : MvPolynomial (Fin (m + 1)) k) ∉
      pt (piota σ f) (genericPoint (baseFreeOpen σ : Scheme.{u}))) :
    KLOS.Lsim.genVal L (σ j) =
      (Stacks.Chow.functionFieldEquiv_openImmersion (baseFreeOpen σ).ι).symm
        (quot (piota σ f) (MvPolynomial.X j) (MvPolynomial.X a)
          (MvPolynomial.isHomogeneous_X k j) (MvPolynomial.isHomogeneous_X k a) ha) •
      KLOS.Lsim.genVal L (σ a) := by
  have hη : (baseFreeOpen σ).ι (genericPoint (baseFreeOpen σ : Scheme.{u})) ∈
      Stacks.ProjectiveFromSections.nvCover σ a :=
    (mem_nvCover_iff_notMem_pt (f := f) σ _ a).2 ha
  have hT : genericPoint X ∈ Stacks.ProjectiveFromSections.nvCover σ a :=
    ((genericPoint_spec X).mem_open_set_iff (Stacks.ProjectiveFromSections.nvCover σ a).isOpen).mpr
      ⟨_, Set.mem_univ _, hη⟩
  rw [genVal_eq_smul_germ σ a j _ hT (Stacks.ProjectiveFromSections.ratio σ a j)
    (Stacks.ProjectiveFromSections.ratio_smul σ a j).symm]
  congr 1
  symm
  rw [RingEquiv.symm_apply_eq]
  exact quot_eq_functionFieldEquiv_germ σ a j ha hT

end KLOS.Ji.V2

end
