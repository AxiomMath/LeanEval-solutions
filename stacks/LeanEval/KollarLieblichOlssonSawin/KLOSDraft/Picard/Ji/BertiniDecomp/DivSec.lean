module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.VeroneseSep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.DivSecExact
public import StacksFrontier.AlgebraicGeometry.SectionProduct.MonoidalRightUnitorCompare

set_option maxSynthPendingDepth 3

/-!
# Sections vanishing on a divisor are multiples

Part of the Bertini decomposition in Ji's argument. If a section of `M ⊗ N` (or `N ⊗ M`)
restricts to zero on the zero scheme of a nonzero section `σ` of an invertible sheaf `N` on an
integral scheme, then it is a multiple of `σ` by a section `u` of `M`. This is specialised to
tensor powers of an invertible `L`: a section `s` of `L` vanishing on the zero scheme of a
nonzero `σ ∈ Γ(L^d)` is `σ · u` for `u ∈ Γ(L^{1-d})`.

## Main results
* `KLOS.Ji.unitOfSection_eq_ofUnitHom` : the unit-hom form of a section agrees with `ofUnitHom`.
* `KLOS.Ji.exists_mulRight_eq_of_pullbackGlobalSections_eq_zero` : right-multiple version of the statement above.
* `KLOS.Ji.exists_mulLeft_eq_of_pullbackGlobalSections_eq_zero` : left-multiple version.
* `KLOS.Ji.exists_mulSec_eq_of_resSec_zeroSubscheme_eq_zero` : the statement for tensor powers.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits MonoidalCategory Stacks.Ample

universe u

namespace KLOS.Ji

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

open Stacks.ProductFamilyTwist (unitOfSection)

theorem unitOfSection_eq_ofUnitHom {X : Scheme.{u}} (N : X.Modules) (σ : Γ(N, ⊤)) :
    unitOfSection N σ =
      Stacks.SectionProduct.ofUnitHom
        (N.unitHomEquiv.symm (Stacks.Divisors.sectionsOfTop N σ)) := by
  rfl

theorem exists_mulRight_eq_of_pullbackGlobalSections_eq_zero {X : Scheme.{u}} [IsIntegral X]
    (N M : X.Modules) [IsInvertibleModule X N] [IsInvertibleModule X M]
    (σ : Γ(N, ⊤)) (hσ : σ ≠ 0) (t : Γ(M ⊗ N, ⊤))
    (ht : pullbackGlobalSections (Stacks.Divisors.zeroScheme X N σ).subschemeι (M ⊗ N) t = 0) :
    ∃ u : Γ(M, ⊤), (Stacks.TensorSectionNonvanishing.mulRight M (unitOfSection N σ)).app ⊤ u =
      t := by
  set s := Stacks.Divisors.sectionsOfTop N σ with hs
  have hev : s.eval (op ⊤) = σ := Stacks.Divisors.sectionsOfTop_eval_top N σ
  have hreg := isRegularSection_of_eval_top_ne_zero N s (by rw [hev]; exact hσ)
  have h1 := tensorProductRightUnitor_inv_comp_sheafifyWhiskerLeft X M (N.unitHomEquiv.symm s)
  set cmp := Stacks.AmplePullbackPart1.tensorIsoTensorModules X M N with hcmp
  have ht' : pullbackGlobalSections (zeroScheme X N (s.eval (op ⊤))).subschemeι
      (Stacks.RelativeVeryAmple.tensorModules X M N) (cmp.hom.val.app (op ⊤) t) = 0 := by
    rw [hev]
    exact (Stacks.AlgebraicGeometry.ChartBaseChange.pullbackGlobalSections_hom_eq_zero_iff _
      cmp.hom t).2 ht
  obtain ⟨u, hu⟩ := exists_app_eq_of_pullbackGlobalSections_eq_zero N M s hreg
    (cmp.hom.val.app (op ⊤) t) ht'
  refine ⟨u, ?_⟩
  have e : (Stacks.TensorSectionNonvanishing.mulRight M
      (Stacks.SectionProduct.ofUnitHom (N.unitHomEquiv.symm s)) ≫ cmp.hom).app ⊤ u =
      cmp.hom.app ⊤ t := by
    rw [← h1]; exact hu
  have e' : cmp.hom.app ⊤ ((Stacks.TensorSectionNonvanishing.mulRight M
      (Stacks.SectionProduct.ofUnitHom (N.unitHomEquiv.symm s))).app ⊤ u) = cmp.hom.app ⊤ t := e
  have e2 := congrArg (cmp.inv.app ⊤) e'
  have k : ∀ x, cmp.inv.app ⊤ (cmp.hom.app ⊤ x) = x := fun x => by
    exact congrArg (fun φ : M ⊗ N ⟶ M ⊗ N => φ.val.app (op ⊤) x) cmp.hom_inv_id
  rw [k, k] at e2
  exact e2

theorem mulLeft_comp_braiding_hom {X : Scheme.{u}} (N M : X.Modules) (e : 𝟙_ X.Modules ⟶ N) :
    Stacks.TensorSectionNonvanishing.mulLeft e M ≫ (β_ N M).hom =
      Stacks.TensorSectionNonvanishing.mulRight M e := by
  unfold Stacks.TensorSectionNonvanishing.mulLeft Stacks.TensorSectionNonvanishing.mulRight
  rw [Category.assoc, BraidedCategory.braiding_naturality_left]
  have : (β_ (𝟙_ X.Modules) M).hom = (λ_ M).hom ≫ (ρ_ M).inv := by
    rw [← cancel_mono (ρ_ M).hom]
    simp
  rw [this]
  simp

theorem exists_mulLeft_eq_of_pullbackGlobalSections_eq_zero {X : Scheme.{u}} [IsIntegral X]
    (N M : X.Modules) [IsInvertibleModule X N] [IsInvertibleModule X M]
    (σ : Γ(N, ⊤)) (hσ : σ ≠ 0) (t : Γ(N ⊗ M, ⊤))
    (ht : pullbackGlobalSections (Stacks.Divisors.zeroScheme X N σ).subschemeι (N ⊗ M) t = 0) :
    ∃ u : Γ(M, ⊤), (Stacks.TensorSectionNonvanishing.mulLeft (unitOfSection N σ) M).app ⊤ u =
      t := by
  obtain ⟨u, hu⟩ := exists_mulRight_eq_of_pullbackGlobalSections_eq_zero N M σ hσ
    ((β_ N M).hom.val.app (op ⊤) t)
    ((Stacks.AlgebraicGeometry.ChartBaseChange.pullbackGlobalSections_hom_eq_zero_iff _
      (β_ N M).hom t).2 ht)
  refine ⟨u, ?_⟩
  have e : (β_ N M).hom.app ⊤ ((Stacks.TensorSectionNonvanishing.mulLeft (unitOfSection N σ) M).app
      ⊤ u) = (β_ N M).hom.app ⊤ t := by
    rw [← mulLeft_comp_braiding_hom] at hu
    exact hu
  have k : ∀ x, (β_ N M).inv.app ⊤ ((β_ N M).hom.app ⊤ x) = x := fun x =>
    congrArg (fun φ : N ⊗ M ⟶ N ⊗ M => φ.val.app (op ⊤) x) (β_ N M).hom_inv_id
  have e2 := congrArg ((β_ N M).inv.app ⊤) e
  rw [k, k] at e2
  exact e2

theorem resSec_eq_pullbackGlobalSections' {C X : Scheme.{u}} (j : C ⟶ X) (E : X.Modules)
    (t : Γ(E, ⊤)) : resSec j E t = pullbackGlobalSections j E t := by
  rw [← Stacks.AlgebraicGeometry.ChartBaseChange.pullbackSection_top_eq_pullbackGlobalSections j
    E le_top t]
  unfold Scheme.Modules.pullbackSection resSec
    Stacks.AlgebraicGeometry.PullbackUnit.pullbackSection
  change _ = ConcreteCategory.hom (((Scheme.Modules.pullback j).obj E).val.map (𝟙 _)) _
  simp
  rfl

/-- **Divisibility by a nonzero section** (`X` integral): a section `s` of `L` vanishing on the zero
scheme of a nonzero `σ ∈ Γ(L^d)` is `σ · u` for some `u ∈ Γ(L^{1-d})`.  Proved from the exact
sequence `0 → M → M ⊗ N → i_* i^* (M ⊗ N) → 0` of a regular section and left exactness of `Γ`. -/
theorem exists_mulSec_eq_of_resSec_zeroSubscheme_eq_zero {X : Scheme.{u}} [IsIntegral X]
    (L : X.Modules) [IsInvertibleModule X L] (d : ℕ) (_hd : 1 ≤ d)
    (σ : Γ(tensorPowModule X L (d : ℤ), ⊤)) (hσ : σ ≠ 0) (s : Γ(L, ⊤))
    (hs : resSec (Stacks.Chow.zeroSchemeOfSection X (tensorPowModule X L (d : ℤ)) σ).subschemeι
      L s = 0) :
    ∃ u : Γ(tensorPowModule X L (1 - (d : ℤ)), ⊤),
      mulSec (L₀ := L) (show (d : ℤ) + (1 - (d : ℤ)) = ((1 : ℕ) : ℤ) by push_cast; ring) σ u =
        (tensorPowModuleOneIso X L).inv.app ⊤ s := by
  have h1 : (d : ℤ) + (1 - (d : ℤ)) = ((1 : ℕ) : ℤ) := by push_cast; ring
  set θ := Stacks.AmpleEventualGeneration.tensorPowAdd (X := X) (L := L) h1 with hθ
  set σ' := (tensorPowModuleOneIso X L).inv.app ⊤ s with hσ'
  have ht : pullbackGlobalSections
      (Stacks.Divisors.zeroScheme X (tensorPowModule X L (d : ℤ)) σ).subschemeι
      (tensorPowModule X L (d : ℤ) ⊗ tensorPowModule X L (1 - (d : ℤ))) (θ.inv.app ⊤ σ') = 0 := by
    rw [resSec_eq_pullbackGlobalSections', Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme] at hs
    have h2 := (Stacks.AlgebraicGeometry.ChartBaseChange.pullbackGlobalSections_hom_eq_zero_iff
      (Stacks.Divisors.zeroScheme X (tensorPowModule X L (d : ℤ)) σ).subschemeι
      (tensorPowModuleOneIso X L).inv s).2 hs
    exact (Stacks.AlgebraicGeometry.ChartBaseChange.pullbackGlobalSections_hom_eq_zero_iff _
      θ.inv σ').2 h2
  obtain ⟨u, hu⟩ := exists_mulLeft_eq_of_pullbackGlobalSections_eq_zero
    (tensorPowModule X L (d : ℤ)) (tensorPowModule X L (1 - (d : ℤ))) σ hσ _ ht
  refine ⟨u, ?_⟩
  rw [mulSec_eq_app]
  have : θ.hom.app ⊤ (θ.inv.app ⊤ σ') = σ' :=
    congrArg (fun φ : tensorPowModule X L ((1 : ℕ) : ℤ) ⟶ tensorPowModule X L ((1 : ℕ) : ℤ) =>
      φ.val.app (op ⊤) σ') θ.inv_hom_id
  rw [← this]
  exact congrArg (θ.hom.app ⊤) hu

end Ji
end KLOS
