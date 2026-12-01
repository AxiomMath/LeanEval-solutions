module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Embed.OverBase
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Morphism
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange
public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreImmersion
public import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Charts

set_option maxSynthPendingDepth 3

/-!
# Adding a section to a generating family preserves "immersion"

For `t₀,…,tₙ` generating `M` and `σ ∈ Γ(M)`, let `φ' = φ_{(t,σ)} : Y → ℙⁿ⁺¹_K`.  It lands in the
open `U = ⋃_{k ≤ n} D₊(x_k)`, and on `U` the sections `x₀,…,xₙ` generate `𝒪(1)|_U` and define the
linear projection `pr : U → ℙⁿ_K` (Stacks 01ND).  By naturality `ℓ ≫ pr = φ_t` where
`ℓ : Y → U` is `φ'` corestricted; as immersions cancel on the left (`IsImmersion.of_comp`),
`φ_t` an immersion implies `ℓ`, hence `φ' = ℓ ≫ ι_U`, an immersion.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Ample Stacks.AmpleProjectiveImmersion
  CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Hartshorne.Embed

section Monoidal

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

open Stacks.ProjectiveFromSections

/-- The open `U = ⋃_{k ≤ n} D₊(x_k) ⊆ ℙⁿ⁺¹_S` (the complement of the point `[0:…:0:1]`). -/
def projUOpen (n : ℕ) (S : Scheme.{u}) : (projectiveSpaceOver (n + 1) S).Opens :=
  ⨆ k : Fin (n + 1), projectiveSpaceOver.standardChart (n + 1) S (Fin.castSucc k)

variable {S : Scheme.{u}} {Y : Scheme.{u}} {M : Y.Modules} [IsInvertibleModule Y M] {n : ℕ}
  (f : Y ⟶ S) {s : Fin (n + 2) → Γ(M, ⊤)} (hs : GeneratesStalks s)

/-- The morphism of a generating family `s` on `Y` maps the chart `Y_{s_i}` into the `i`-th
standard chart. -/
theorem preimage_standardChart_toProjectiveSpaceOver (i : Fin (n + 2)) :
    toProjectiveSpaceOver s hs f ⁻¹ᵁ projectiveSpaceOver.standardChart (n + 1) S i =
      nvCover s i :=
  Stacks.AmpleImmersionReduction.preimage_standardChart s hs _
    (fun k => ι_toProjectiveSpaceOver s hs f k) i

/-- `toProjectiveSpaceOver s` lands in `U`, if the first `n+1` sections already generate. -/
theorem range_toProjectiveSpaceOver_subset {t : Fin (n + 1) → Γ(M, ⊤)}
    (ht : GeneratesStalks t) (hts : ∀ k, t k = s (Fin.castSucc k)) :
    Set.range (toProjectiveSpaceOver s hs f).base ⊆ (projUOpen n S : Set _) := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨k, hk⟩ := exists_mem_nvCover_of_generatesStalks t ht y
  have hk' : y ∈ nvCover s (Fin.castSucc k) := by
    show y ∈ nvOpen M (s (Fin.castSucc k))
    rw [← hts k]
    exact hk
  rw [← preimage_standardChart_toProjectiveSpaceOver f hs] at hk'
  exact (TopologicalSpace.Opens.mem_iSup.2 ⟨k, hk'⟩)


variable (n S) in
/-- `𝒪(1)` restricted to `U`. -/
abbrev projUModule : (projUOpen n S).toScheme.Modules :=
  (Scheme.Modules.pullback (projUOpen n S).ι).obj (projectiveSpaceTwistingSheaf (n + 1) S)

instance (n : ℕ) (S : Scheme.{u}) : IsInvertibleModule (projUOpen n S).toScheme (projUModule S n) :=
  inferInstance

variable (n S) in
/-- The coordinates `x₀,…,xₙ` restricted to `U`. -/
def projUSection (k : Fin (n + 1)) : Γ(projUModule S n, ⊤) :=
  pullbackGlobalSections (projUOpen n S).ι _
    (OverBase.projectiveSpaceCoordSection (n + 1) S (Fin.castSucc k))


variable (n S) in
theorem generatesStalks_projUSection : GeneratesStalks (projUSection S n) := by
  refine Stacks.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _ fun x => ?_
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 x.2
  refine ⟨k, ?_⟩
  show x ∈ Stacks.Ample.nonvanishingLocus _ (projUSection S n k)
  refine Stacks.TwistPullbackPinned.mem_nonvanishingLocus_pullbackGlobalSections
    (projUOpen n S).ι _ _ ?_
  refine Stacks.TwistPullbackPinned.mem_nonvanishingLocus_pullbackGlobalSections
    (projectiveSpaceOver.toIntegralAtUniverse (n + 1) S) _ _ ?_
  exact Stacks.TwistPullbackPinned.mem_nonvanishingLocus_coordGlobalSection (Fin.castSucc k) hk

variable (n S) in
/-- The linear projection `U → ℙⁿ_S` from the point `[0:…:0:1]`. -/
def projUMap : (projUOpen n S).toScheme ⟶ projectiveSpaceOver n S :=
  toProjectiveSpaceOver (projUSection S n) (generatesStalks_projUSection S n)
    ((projUOpen n S).ι ≫ (projectiveSpaceOver (n + 1) S ↘ S))


theorem toProjectiveSpaceOver_congr_family {r : ℕ} {t t' : Fin (r + 1) → Γ(M, ⊤)} (h : t = t')
    (ht : GeneratesStalks t) (ht' : GeneratesStalks t') (f : Y ⟶ S) :
    toProjectiveSpaceOver t ht f = toProjectiveSpaceOver t' ht' f := by
  subst h; rfl

theorem toProjectiveSpaceOver_congr_base {r : ℕ} {t : Fin (r + 1) → Γ(M, ⊤)}
    (ht : GeneratesStalks t) {f f' : Y ⟶ S} (h : f = f') :
    toProjectiveSpaceOver t ht f = toProjectiveSpaceOver t ht f' := by
  subst h; rfl

/-- **Key naturality.**  `ℓ ≫ pr = φ_t`. -/
theorem lift_comp_projUMap {t : Fin (n + 1) → Γ(M, ⊤)}
    (ht : GeneratesStalks t) (hts : ∀ k, t k = s (Fin.castSucc k))
    (ℓ : Y ⟶ (projUOpen n S).toScheme) (hℓ : ℓ ≫ (projUOpen n S).ι = toProjectiveSpaceOver s hs f) :
    ℓ ≫ projUMap S n = toProjectiveSpaceOver t ht f := by
  have hf : ℓ ≫ ((projUOpen n S).ι ≫ (projectiveSpaceOver (n + 1) S ↘ S)) = f := by
    rw [← Category.assoc, hℓ]; exact toProjectiveSpaceOver_fst s hs f
  have hu' : GeneratesStalks (fun i => pullbackGlobalSections ℓ (projUModule S n)
      (projUSection S n i)) :=
    (Stacks.ProjectiveSpaceModuli.pullbackTuple ℓ
      ⟨projUModule S n, inferInstance, projUSection S n, generatesStalks_projUSection S n⟩).generates
  have hnat := Stacks.ProjectiveFromSections.comp_toProjectiveSpaceOver (projUSection S n)
    (generatesStalks_projUSection S n) ((projUOpen n S).ι ≫ (projectiveSpaceOver (n + 1) S ↘ S))
    (u := 𝟙 S) (g := ℓ) (f' := ℓ ≫ (projUOpen n S).ι ≫ (projectiveSpaceOver (n + 1) S ↘ S))
    (by simp) hu'
  rw [projectiveSpaceOverMap_id, Category.comp_id] at hnat
  change _ = ℓ ≫ projUMap S n at hnat
  rw [← hnat, toProjectiveSpaceOver_congr_base hu' hf]
  obtain ⟨α, hα⟩ := OverBase.exists_iso_pullback_toProjectiveSpaceOver s hs f
  have hα' : ∃ α : (Scheme.Modules.pullback (ℓ ≫ (projUOpen n S).ι)).obj
      (projectiveSpaceTwistingSheaf (n + 1) S) ≅ M, ∀ i, α.hom.app ⊤
        (pullbackGlobalSections (ℓ ≫ (projUOpen n S).ι) _
          (OverBase.projectiveSpaceCoordSection (n + 1) S i)) = s i := by
    rw [hℓ]; exact ⟨α, hα⟩
  obtain ⟨α', hα'⟩ := hα'
  let β : M ≅ (Scheme.Modules.pullback ℓ).obj (projUModule S n) :=
    α'.symm ≪≫ ((Scheme.Modules.pullbackComp ℓ (projUOpen n S).ι).app
      (projectiveSpaceTwistingSheaf (n + 1) S)).symm
  have ht' : GeneratesStalks (fun j => Scheme.Modules.Hom.app β.hom ⊤ (t j)) :=
    Stacks.ProductFamilyTwist.generatesStalks_congr β ht
  have hfam : (fun i => pullbackGlobalSections ℓ (projUModule S n) (projUSection S n i)) =
      fun j => Scheme.Modules.Hom.app β.hom ⊤ (t j) := by
    funext j
    rw [hts j, ← hα' (Fin.castSucc j)]
    set x0 := pullbackGlobalSections (ℓ ≫ (projUOpen n S).ι)
      (projectiveSpaceTwistingSheaf (n + 1) S)
      (OverBase.projectiveSpaceCoordSection (n + 1) S (Fin.castSucc j)) with hx0
    have h1 : α'.inv.app ⊤ (α'.hom.app ⊤ x0) = x0 :=
      AlgebraicGeometry.SectionsEqualizer.moduleIso_hom_inv_app α'.symm x0
    have h3 : ((Scheme.Modules.pullbackComp ℓ (projUOpen n S).ι).inv.app
        (projectiveSpaceTwistingSheaf (n + 1) S)).app ⊤ x0 =
        pullbackGlobalSections ℓ (projUModule S n) (projUSection S n j) := by
      rw [hx0, ← AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp]
      exact congrArg (fun a => a.app ⊤
        (pullbackGlobalSections ℓ (projUModule S n) (projUSection S n j)))
        ((Scheme.Modules.pullbackComp ℓ (projUOpen n S).ι).app
          (projectiveSpaceTwistingSheaf (n + 1) S)).hom_inv_id
    rw [← h3]
    change _ = ((Scheme.Modules.pullbackComp ℓ (projUOpen n S).ι).inv.app
        (projectiveSpaceTwistingSheaf (n + 1) S)).app ⊤ (α'.inv.app ⊤ (α'.hom.app ⊤ x0))
    rw [h1]
  rw [toProjectiveSpaceOver_congr_family hfam hu' ht' f]
  exact Stacks.AmpleFibreNeighbourhood.toProjectiveSpaceOver_congr f β t ht ht'


/-- **Immersions persist when a section is added.** -/
theorem isImmersion_toProjectiveSpaceOver_of_castSucc {t : Fin (n + 1) → Γ(M, ⊤)}
    (ht : GeneratesStalks t) (hts : ∀ k, t k = s (Fin.castSucc k))
    [IsImmersion (toProjectiveSpaceOver t ht f)] :
    IsImmersion (toProjectiveSpaceOver s hs f) := by
  have hr := range_toProjectiveSpaceOver_subset f hs ht hts
  let ℓ : Y ⟶ (projUOpen n S).toScheme := IsOpenImmersion.lift (projUOpen n S).ι
    (toProjectiveSpaceOver s hs f) (by rwa [Scheme.Opens.range_ι])
  have hℓ : ℓ ≫ (projUOpen n S).ι = toProjectiveSpaceOver s hs f :=
    IsOpenImmersion.lift_fac _ _ _
  have key := lift_comp_projUMap f hs ht hts ℓ hℓ
  have : IsImmersion (ℓ ≫ projUMap S n) := by rw [key]; infer_instance
  have : IsImmersion ℓ := IsImmersion.of_comp ℓ (projUMap S n)
  rw [← hℓ]
  infer_instance

end Monoidal

end KLOS.Bertini.Hartshorne.Embed

end
