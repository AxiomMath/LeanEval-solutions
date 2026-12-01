module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadV5Model
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjSectionsUniqueness

set_option maxSynthPendingDepth 3

/-!
# Compatibility of the sections maps of two models related by a base change
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample
  Stacks.ProjectiveFromSections

universe u

namespace KLOS.Ji

section Cover

variable {Z : Scheme.{u}} {N : Z.Modules} [IsInvertibleModule Z N]

open CategoryTheory.MonoidalCategory in
open scoped Stacks.TensorSectionNonvanishing in
attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory in
/-- Every point lies in the nonvanishing locus of some degree-`n` monomial in a generating family
of sections of `N`. -/
theorem exists_isMonomial_mem_nv' {m : ℕ} {s : Fin (m + 1) → Γ(N, ⊤)} (hs : GeneratesStalks s)
    (n : ℕ) (hn : 1 ≤ n) (x : Z) :
    ∃ u, IsMonomial s n u ∧ x ∈ nvOpen (tensorPowModule Z N (n : ℤ)) u := by
  obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks s hs x
  have hi' : x ∈ nvOpen (tensorPowModule Z N (1 : ℕ)) ((tensorPowModuleOneIso Z N).inv.app ⊤ (s i)) := by
    have h : x ∈ nonvanishingLocus (tensorPowModule Z N 1)
        ((tensorPowModuleOneIso Z N).symm.hom.app ⊤ (s i)) := by
      rw [nonvanishingLocus_congr (tensorPowModuleOneIso Z N).symm (s i)]
      exact hi
    exact h
  induction n, hn using Nat.le_induction with
  | base => exact ⟨_, IsMonomial.base i, hi'⟩
  | succ n hn ih =>
    obtain ⟨u, hu, hxu⟩ := ih
    refine ⟨_, IsMonomial.mul hu i, ?_⟩
    have := Stacks.ProductFamilyTwist.nvOpen_prodSection u ((tensorPowModuleOneIso Z N).inv.app ⊤ (s i))
    have h2 : x ∈ nvOpen _ (Stacks.ProductFamilyTwist.prodSection u ((tensorPowModuleOneIso Z N).inv.app ⊤ (s i))) := by
      rw [this]; exact ⟨hxu, hi'⟩
    have h3 : x ∈ nonvanishingLocus (tensorPowModule Z N ((n + 1 : ℕ) : ℤ))
        ((Stacks.AmpleEventualGeneration.tensorPowAdd (L := N) (a := (n : ℤ)) (b := 1)
          (c := ((n + 1 : ℕ) : ℤ)) (by push_cast; rfl)).hom.app ⊤
          (Stacks.ProductFamilyTwist.prodSection u ((tensorPowModuleOneIso Z N).inv.app ⊤ (s i)))) := by
      rw [nonvanishingLocus_congr]
      exact h2
    exact h3

end Cover

section Compat

variable {Y Z₀ Z₁ : Scheme.{u}} (g₀ : Y ⟶ Z₀) (g₁ : Y ⟶ Z₁) (h : Z₁ ⟶ Z₀) (hg : g₁ ≫ h = g₀)
  (N₀ : Z₀.Modules) [IsInvertibleModule Z₀ N₀] (L : Y.Modules) [IsInvertibleModule Y L]
  (ι₀ : L ≅ (Scheme.Modules.pullback g₀).obj N₀)

/-- If `g₀ = g₁ ≫ h`, an identification `L ≅ g₀^* N₀` gives `L ≅ g₁^* (h^* N₀)`. -/
def iotaComp : L ≅ (Scheme.Modules.pullback g₁).obj ((Scheme.Modules.pullback h).obj N₀) :=
  ι₀ ≪≫ (Scheme.Modules.pullbackCongr hg.symm).app N₀ ≪≫
    ((Scheme.Modules.pullbackComp g₁ h).app N₀).symm

theorem iotaComp_app (t : Γ(N₀, ⊤)) (y : Γ(L, ⊤))
    (hy : Scheme.Modules.Hom.app ι₀.hom ⊤ y = pullbackGlobalSections g₀ N₀ t) :
    Scheme.Modules.Hom.app (iotaComp g₀ g₁ h hg N₀ L ι₀).hom ⊤ y =
      pullbackGlobalSections g₁ _ (pullbackGlobalSections h N₀ t) := by
  have h1 : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hg.symm).app N₀).hom ⊤
      (pullbackGlobalSections g₀ N₀ t) = pullbackGlobalSections (g₁ ≫ h) N₀ t :=
    Stacks.Chow.FreeTower.pullbackGlobalSections_congr hg.symm N₀ t
  have h2 := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp g₁ h N₀ t
  show Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g₁ h).app N₀).inv ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hg.symm).app N₀).hom ⊤
      (Scheme.Modules.Hom.app ι₀.hom ⊤ y)) = _
  rw [hy, h1, ← h2]
  exact Scheme.Modules.app_inv_app ((Scheme.Modules.pullbackComp g₁ h).app N₀) ⊤ _

end Compat

section CompatMon

variable {Y Z₀ Z₁ : Scheme.{u}} (g₀ : Y ⟶ Z₀) (g₁ : Y ⟶ Z₁) (h : Z₁ ⟶ Z₀) (hg : g₁ ≫ h = g₀)
  (N₀ : Z₀.Modules) [IsInvertibleModule Z₀ N₀] (L : Y.Modules) [IsInvertibleModule Y L]
  (ι₀ : L ≅ (Scheme.Modules.pullback g₀).obj N₀) {m : ℕ} (s : Fin (m + 1) → Γ(L, ⊤))
  (σ : Fin (m + 1) → Γ(N₀, ⊤))
  (hι₀ : ∀ i, Scheme.Modules.Hom.app ι₀.hom ⊤ (s i) = pullbackGlobalSections g₀ N₀ (σ i))

/-- The comparison of sections along `h`, `Γ(Z₀, N₀^d) → Γ(Z₁, (h^*N₀)^d)`. -/
abbrev psiH (d : ℕ) (x : Γ(tensorPowModule Z₀ N₀ (d : ℤ), ⊤)) :
    Γ(tensorPowModule Z₁ ((Scheme.Modules.pullback h).obj N₀) (d : ℤ), ⊤) :=
  embX h N₀ ((Scheme.Modules.pullback h).obj N₀) (Iso.refl _) d x

theorem hι_refl (i : Fin (m + 1)) :
    Scheme.Modules.Hom.app (Iso.refl ((Scheme.Modules.pullback h).obj N₀)).hom ⊤
      (pullbackGlobalSections h N₀ (σ i)) = pullbackGlobalSections h N₀ (σ i) := rfl

include hι₀

theorem exists_monomial_psiH {n : ℕ}
    {t : Γ(tensorPowModule Z₁ ((Scheme.Modules.pullback h).obj N₀) (n : ℤ), ⊤)}
    (ht : IsMonomial (fun i => pullbackGlobalSections h N₀ (σ i)) n t) :
    ∃ t₀, IsMonomial σ n t₀ ∧ psiH h N₀ n t₀ = t := by
  induction ht with
  | base i =>
    exact ⟨_, IsMonomial.base i, embX_one h N₀ _ (Iso.refl _)
      (fun i => pullbackGlobalSections h N₀ (σ i)) σ (hι_refl h N₀ σ) i⟩
  | mul ht i ih =>
    obtain ⟨t₀, ht₀, rfl⟩ := ih
    exact ⟨_, IsMonomial.mul ht₀ i, embX_mulSec h N₀ _ (Iso.refl _)
      (fun i => pullbackGlobalSections h N₀ (σ i)) σ (hι_refl h N₀ σ) t₀ i⟩

theorem embX_psiH_monomial {n : ℕ} {t₀ : Γ(tensorPowModule Z₀ N₀ (n : ℤ), ⊤)}
    (ht : IsMonomial σ n t₀) :
    embX g₁ ((Scheme.Modules.pullback h).obj N₀) L (iotaComp g₀ g₁ h hg N₀ L ι₀) n
        (psiH h N₀ n t₀) = embX g₀ N₀ L ι₀ n t₀ := by
  have hι₁ : ∀ i, Scheme.Modules.Hom.app (iotaComp g₀ g₁ h hg N₀ L ι₀).hom ⊤ (s i) =
      pullbackGlobalSections g₁ _ (pullbackGlobalSections h N₀ (σ i)) :=
    fun i => iotaComp_app g₀ g₁ h hg N₀ L ι₀ (σ i) (s i) (hι₀ i)
  induction ht with
  | base i =>
    unfold psiH
    rw [embX_one h N₀ _ (Iso.refl _) (fun i => pullbackGlobalSections h N₀ (σ i)) σ
        (hι_refl h N₀ σ) i,
      embX_one g₁ _ L (iotaComp g₀ g₁ h hg N₀ L ι₀) s
        (fun i => pullbackGlobalSections h N₀ (σ i)) hι₁ i,
      embX_one g₀ N₀ L ι₀ s σ hι₀ i]
  | mul ht i ih =>
    unfold psiH at ih ⊢
    rw [embX_mulSec h N₀ _ (Iso.refl _) (fun i => pullbackGlobalSections h N₀ (σ i)) σ
        (hι_refl h N₀ σ),
      embX_mulSec g₁ _ L (iotaComp g₀ g₁ h hg N₀ L ι₀) s
        (fun i => pullbackGlobalSections h N₀ (σ i)) hι₁,
      embX_mulSec g₀ N₀ L ι₀ s σ hι₀, ih]

end CompatMon

section Rigid

variable {Y Z₀ : Scheme.{u}} (g₀ : Y ⟶ Z₀)
  (N₀ : Z₀.Modules) [IsInvertibleModule Z₀ N₀] (L : Y.Modules) [IsInvertibleModule Y L]
  (ι₀ : L ≅ (Scheme.Modules.pullback g₀).obj N₀) {m : ℕ} (σ : Fin (m + 1) → Γ(N₀, ⊤))

theorem iSup_nonvanishingOpen_embX (hσ : GeneratesStalks σ) (d : ℕ) (hd : 1 ≤ d) :
    ⨆ t : {t : Γ(tensorPowModule Z₀ N₀ (d : ℤ), ⊤) // IsMonomial σ d t},
      Stacks.NonvanishingOpen.nonvanishingOpen Y (tensorPowModule Y L (d : ℤ))
        (embX g₀ N₀ L ι₀ d t.1) = ⊤ := by
  refine top_unique fun y _ => ?_
  obtain ⟨t, ht, hyt⟩ := exists_isMonomial_mem_nv' hσ d hd (g₀ y)
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨⟨t, ht⟩, ?_⟩
  have h1 := Stacks.TwistPullbackPinned.mem_nonvanishingLocus_pullbackGlobalSections g₀
    (tensorPowModule Z₀ N₀ (d : ℤ)) t hyt
  have h2 : y ∈ nonvanishingLocus (tensorPowModule Y L (d : ℤ))
      (Scheme.Modules.Hom.app (dIso g₀ N₀ L ι₀ d).symm.hom ⊤
        (pullbackGlobalSections g₀ (tensorPowModule Z₀ N₀ (d : ℤ)) t)) := by
    rw [nonvanishingLocus_congr (dIso g₀ N₀ L ι₀ d).symm]
    exact h1
  exact h2

end Rigid

section CompatMain

variable {Y Z₀ Z₁ : Scheme.{u}} (g₀ : Y ⟶ Z₀) (g₁ : Y ⟶ Z₁) (h : Z₁ ⟶ Z₀) (hg : g₁ ≫ h = g₀)
  (N₀ : Z₀.Modules) [IsInvertibleModule Z₀ N₀] (L : Y.Modules) [IsInvertibleModule Y L]
  (ι₀ : L ≅ (Scheme.Modules.pullback g₀).obj N₀)

/-- The comparison morphism `L^d ⟶ g₁^*((h^*N₀)^d)` obtained from `ι₀` through `g₀ = g₁ ≫ h`. -/
def compB (d : ℕ) : tensorPowModule Y L (d : ℤ) ⟶
    (Scheme.Modules.pullback g₁).obj
      (tensorPowModule Z₁ ((Scheme.Modules.pullback h).obj N₀) (d : ℤ)) :=
  (dIso g₀ N₀ L ι₀ d).hom ≫
    ((Scheme.Modules.pullbackCongr hg.symm).app (tensorPowModule Z₀ N₀ (d : ℤ))).hom ≫
    ((Scheme.Modules.pullbackComp g₁ h).app (tensorPowModule Z₀ N₀ (d : ℤ))).inv ≫
    (Scheme.Modules.pullback g₁).map
      (dIso h N₀ ((Scheme.Modules.pullback h).obj N₀) (Iso.refl _) d).inv

theorem compB_embX (d : ℕ) (x : Γ(tensorPowModule Z₀ N₀ (d : ℤ), ⊤)) :
    Scheme.Modules.Hom.app (compB g₀ g₁ h hg N₀ L ι₀ d) ⊤ (embX g₀ N₀ L ι₀ d x) =
      pullbackGlobalSections g₁ _ (psiH h N₀ d x) := by
  have h1 : Scheme.Modules.Hom.app (dIso g₀ N₀ L ι₀ d).hom ⊤ (embX g₀ N₀ L ι₀ d x) =
      pullbackGlobalSections g₀ _ x := Scheme.Modules.app_inv_app (dIso g₀ N₀ L ι₀ d).symm ⊤ _
  have h2 : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hg.symm).app
      (tensorPowModule Z₀ N₀ (d : ℤ))).hom ⊤ (pullbackGlobalSections g₀ _ x) =
      pullbackGlobalSections (g₁ ≫ h) _ x :=
    Stacks.Chow.FreeTower.pullbackGlobalSections_congr hg.symm _ x
  have h3 : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g₁ h).app
      (tensorPowModule Z₀ N₀ (d : ℤ))).inv ⊤ (pullbackGlobalSections (g₁ ≫ h) _ x) =
      pullbackGlobalSections g₁ _ (pullbackGlobalSections h _ x) := by
    rw [← AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp g₁ h _ x]
    exact Scheme.Modules.app_inv_app ((Scheme.Modules.pullbackComp g₁ h).app
      (tensorPowModule Z₀ N₀ (d : ℤ))) ⊤ _
  have h4 := Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality
    g₁ (dIso h N₀ ((Scheme.Modules.pullback h).obj N₀) (Iso.refl _) d).inv
    (pullbackGlobalSections h _ x)
  show Scheme.Modules.Hom.app ((Scheme.Modules.pullback g₁).map
      (dIso h N₀ ((Scheme.Modules.pullback h).obj N₀) (Iso.refl _) d).inv) ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp g₁ h).app
      (tensorPowModule Z₀ N₀ (d : ℤ))).inv ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hg.symm).app
      (tensorPowModule Z₀ N₀ (d : ℤ))).hom ⊤
    (Scheme.Modules.Hom.app (dIso g₀ N₀ L ι₀ d).hom ⊤ (embX g₀ N₀ L ι₀ d x)))) = _
  rw [h1, h2, h3, ← h4]
  rfl

end CompatMain

section CompatThm

variable {Y Z₀ Z₁ : Scheme.{u}} (g₀ : Y ⟶ Z₀) (g₁ : Y ⟶ Z₁) (h : Z₁ ⟶ Z₀) (hg : g₁ ≫ h = g₀)
  (N₀ : Z₀.Modules) [IsInvertibleModule Z₀ N₀] (L : Y.Modules) [IsInvertibleModule Y L]
  (ι₀ : L ≅ (Scheme.Modules.pullback g₀).obj N₀) {m : ℕ} (s : Fin (m + 1) → Γ(L, ⊤))
  (σ : Fin (m + 1) → Γ(N₀, ⊤))
  (hι₀ : ∀ i, Scheme.Modules.Hom.app ι₀.hom ⊤ (s i) = pullbackGlobalSections g₀ N₀ (σ i))

include hι₀ in
/-- **Compatibility of the two sections maps**: if `g₀ = g₁ ≫ h` and `ι₁` is induced from `ι₀`,
then `embX` for the base-changed model, applied to the base change of `x`, is `embX x`. -/
theorem embX_psiH (hσ : GeneratesStalks σ) (d : ℕ) (hd : 1 ≤ d)
    (x : Γ(tensorPowModule Z₀ N₀ (d : ℤ), ⊤)) :
    embX g₁ ((Scheme.Modules.pullback h).obj N₀) L (iotaComp g₀ g₁ h hg N₀ L ι₀) d
        (psiH h N₀ d x) = embX g₀ N₀ L ι₀ d x := by
  have hAB : (dIso g₁ ((Scheme.Modules.pullback h).obj N₀) L (iotaComp g₀ g₁ h hg N₀ L ι₀) d).hom =
      compB g₀ g₁ h hg N₀ L ι₀ d := by
    refine Stacks.AlgebraicGeometry.ProjSectionsUnique.hom_ext_of_iSup_nonvanishingOpen_eq_top
      (fun t : {t : Γ(tensorPowModule Z₀ N₀ (d : ℤ), ⊤) // IsMonomial σ d t} =>
        embX g₀ N₀ L ι₀ d t.1) (iSup_nonvanishingOpen_embX g₀ N₀ L ι₀ σ hσ d hd) ?_
    intro t
    rw [compB_embX, ← embX_psiH_monomial g₀ g₁ h hg N₀ L ι₀ s σ hι₀ t.2]
    exact Scheme.Modules.app_inv_app (dIso g₁ _ L (iotaComp g₀ g₁ h hg N₀ L ι₀) d).symm ⊤ _
  have h1 := compB_embX g₀ g₁ h hg N₀ L ι₀ d x
  rw [← hAB] at h1
  have h2 := congrArg (Scheme.Modules.Hom.app
    (dIso g₁ ((Scheme.Modules.pullback h).obj N₀) L (iotaComp g₀ g₁ h hg N₀ L ι₀) d).inv ⊤) h1
  rw [Scheme.Modules.app_inv_app (dIso g₁ ((Scheme.Modules.pullback h).obj N₀) L
    (iotaComp g₀ g₁ h hg N₀ L ι₀) d) ⊤ _] at h2
  exact h2.symm

end CompatThm

end KLOS.Ji

end
