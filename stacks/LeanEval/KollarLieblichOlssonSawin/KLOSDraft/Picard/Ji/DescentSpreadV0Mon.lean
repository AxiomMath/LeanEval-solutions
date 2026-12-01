module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Gen.PullbackSecMul
public import StacksFrontier.AlgebraicGeometry.TwistTensor.PullbackTensorPowIntBidegree
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartPullbackCotensorator
public import StacksFrontier.AlgebraicGeometry.TensorPowerAssoc.SheafOfModules
public import StacksFrontier.AlgebraicGeometry.AmplePullbackPart1.TensorPowerTensor

set_option maxSynthPendingDepth 3

/-!
# Monomial compatibility of the tensor-power isomorphisms

`tpmIso_mulSec`, `tpmIso_one`, `ptpm_mulSec`, `ptpm_one_app`: the isomorphisms
`tensorPowModuleIsoOfIso` and `pullbackTensorPowModuleIso` are compatible with the product
`mulSec` against a degree-one section.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Ample CategoryTheory.MonoidalCategory

universe u

namespace KLOS.Ji

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

attribute [local implicit_reducible] Stacks.TensorPowers.natTensorPow
  Stacks.SheafOfModules.TensorSheafification.structureSheaf
  PresheafOfModules.toPresheaf PresheafOfModulesOfCommRing.Monoidal.tensorObj
  TopCat.Sheaf TopCat.Presheaf.IsSheaf AlgebraicGeometry.SheafedSpace.sheaf
  Stacks.Ample.tensorPowModule AlgebraicGeometry.SheafOfModules.tensorPow
  Stacks.TensorPowers.intTensorPow

variable {Y : Scheme.{u}} (N N' : Y.Modules) [IsInvertibleModule Y N] [IsInvertibleModule Y N']
  (φ : N ≅ N')

open Stacks.AmplePullbackPart1 Stacks.RelativeVeryAmple Stacks.TensorPowers in
/-- Multiplication in bidegree `(k, 1)`. -/
theorem tensorPowModuleAddIso_one' (Z : Scheme.{u}) (M : Z.Modules)
    [IsInvertibleModule Z M] (k : ℕ) :
    tensorPowModuleAddIso Z M (k : ℤ) 1
      = (tensorIsoTensorModules Z (tensorPowModule Z M (k : ℤ)) (tensorPowModule Z M 1)).symm ≪≫
        whiskerLeftIso (tensorPowModule Z M (k : ℤ)) (tensorPowModuleOneIso Z M) :=
  congrArg (fun z => (tensorIsoTensorModules Z (tensorPowModule Z M (k : ℤ))
      (tensorPowModule Z M 1)).symm ≪≫ z)
    (AlgebraicGeometry.SheafOfModules.tensorPowAddIso_one_right_natCast Z.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Z) M k)

open Stacks.AmplePullbackPart1 Stacks.RelativeVeryAmple Stacks.TensorPowers in
theorem tensorIsoTensorModules_naturality' (Z : Scheme.{u}) {A A' B B' : Z.Modules}
    (f : A ⟶ A') (g : B ⟶ B') :
    (f ⊗ₘ g) ≫ (tensorIsoTensorModules Z A' B').hom
      = (tensorIsoTensorModules Z A B).hom ≫
        Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator.tensorModulesMap Z f g := by
  have comparison (A B : Z.Modules) : (tensorIsoTensorModules Z A B).hom =
      (Stacks.TensorSheafSpellingIso.monoidalTensorIso Z A B).hom :=
    congrArg Iso.hom (Stacks.SheafOfModules.Invertible.tensorIso_eq_tensorObjIso Z.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Z) A B)
  rw [comparison, comparison]
  exact Stacks.TensorSheafSpellingIso.monoidalTensorIso_naturality Z f g

open Stacks.AmplePullbackPart1 Stacks.RelativeVeryAmple Stacks.TensorPowers in
theorem tpmIso_succ_hom (n : ℕ) :
    (tensorPowModuleIsoOfIso Y N N' φ (n+1)).hom =
      (tensorPowModuleIsoOfIso Y N N' φ n).hom ⊗ₘ φ.hom := by
  have key : (tensorPowModuleIsoOfIso Y N N' φ (n+1)).hom =
      ((((tensorIsoTensorModules Y (tensorPowModule Y N (n : ℤ)) (tensorPowModule Y N 1)).symm ≪≫
              tensorPowModule Y N (n : ℤ) ◁ᵢ tensorPowModuleOneIso Y N).symm ≪≫
          tensorModulesMapIso Y (tensorPowModuleIsoOfIso Y N N' φ n)
              (tensorPowModuleOneIso Y N ≪≫ φ ≪≫ (tensorPowModuleOneIso Y N').symm) ≪≫
            ((tensorIsoTensorModules Y (tensorPowModule Y N' (n : ℤ)) (tensorPowModule Y N' 1)).symm ≪≫
                tensorPowModule Y N' (n : ℤ) ◁ᵢ tensorPowModuleOneIso Y N'))).hom := by
    simp only [tensorPowModuleIsoOfIso, tensorPowModuleAddIso_one']
    rfl
  rw [key]
  have hnat : (tensorIsoTensorModules Y (tensorPowModule Y N (n : ℤ)) (tensorPowModule Y N 1)).hom ≫
      (tensorModulesMapIso Y (tensorPowModuleIsoOfIso Y N N' φ n)
        (tensorPowModuleOneIso Y N ≪≫ φ ≪≫ (tensorPowModuleOneIso Y N').symm)).hom =
      ((tensorPowModuleIsoOfIso Y N N' φ n).hom ⊗ₘ
        (tensorPowModuleOneIso Y N ≪≫ φ ≪≫ (tensorPowModuleOneIso Y N').symm).hom) ≫
        (tensorIsoTensorModules Y (tensorPowModule Y N' (n : ℤ)) (tensorPowModule Y N' 1)).hom :=
    (tensorIsoTensorModules_naturality' Y _ _).symm
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rw [reassoc_of% hnat]
  simp only [Iso.hom_inv_id_assoc, Iso.trans_hom, Iso.symm_hom]
  simp only [← MonoidalCategory.id_tensorHom]
  rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_comp_tensorHom]
  simp

open Stacks.TensorSectionNonvanishing Stacks.ProductFamilyTwist Stacks.SectionProduct in
theorem unitMul_tensorHom {F F' G G' : Y.Modules} (e : 𝟙_ Y.Modules ⟶ F) (f : 𝟙_ Y.Modules ⟶ G)
    (u : F ⟶ F') (v : G ⟶ G') :
    unitMul e f ≫ (u ⊗ₘ v) = unitMul (e ≫ u) (f ≫ v) := by
  simp only [unitMul, mulRight, Category.assoc]
  congr 1
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
  simp only [← Category.assoc]
  rw [Category.assoc (ρ_ F).inv, Category.assoc (ρ_ F).inv, whisker_exchange]
  simp only [Category.assoc]
  rw [← reassoc_of% (rightUnitor_inv_naturality u)]

open Stacks.TensorSectionNonvanishing Stacks.ProductFamilyTwist Stacks.SectionProduct in
theorem unitOfSection_app {F F' : Y.Modules} (u : F ⟶ F') (a : Γ(F, ⊤)) :
    unitOfSection F' (u.app ⊤ a) = unitOfSection F a ≫ u := by
  apply (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv Y F').injective
  show globalSection Y F' _ = globalSection Y F' _
  rw [globalSection_comp, globalSection_unitOfSection, globalSection_unitOfSection]

open Stacks.TensorSectionNonvanishing Stacks.ProductFamilyTwist Stacks.SectionProduct in
theorem tensorHom_prodSection {F F' G G' : Y.Modules} (u : F ⟶ F') (v : G ⟶ G')
    (a : Γ(F, ⊤)) (b : Γ(G, ⊤)) :
    (u ⊗ₘ v).app ⊤ (prodSection a b) = prodSection (u.app ⊤ a) (v.app ⊤ b) := by
  unfold prodSection
  rw [unitOfSection_app, unitOfSection_app, ← unitMul_tensorHom, globalSection_comp]

open Stacks.TensorSectionNonvanishing Stacks.ProductFamilyTwist Stacks.SectionProduct in
theorem mulSec_one' (n : ℕ) (t : Γ(tensorPowModule Y N (n : ℤ), ⊤)) (y : Γ(N, ⊤)) :
    mulSec (a := (n : ℤ)) (b := 1) (c := ((n + 1 : ℕ) : ℤ)) (by push_cast; rfl) t
      ((tensorPowModuleOneIso Y N).inv.app ⊤ y) = prodSection t y := by
  have e : (Stacks.AmpleEventualGeneration.tensorPowAdd (L := N) (a := (n : ℤ)) (b := 1)
      (c := ((n + 1 : ℕ) : ℤ)) (by push_cast; rfl)).hom =
      tensorPowModule Y N (n : ℤ) ◁ (tensorPowModuleOneIso Y N).hom := by
    have := congrArg Iso.hom (AlgebraicGeometry.SheafOfModules.tensorPowAddIso_one_right_natCast
      Y.presheaf (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y) N n)
    exact this
  unfold mulSec
  rw [e, ← MonoidalCategory.id_tensorHom, tensorHom_prodSection]
  have h1 : Scheme.Modules.Hom.app (tensorPowModuleOneIso Y N).hom ⊤
      (Scheme.Modules.Hom.app (tensorPowModuleOneIso Y N).inv ⊤ y) = y :=
    Scheme.Modules.app_inv_app (tensorPowModuleOneIso Y N).symm ⊤ y
  rw [h1]
  rfl

open Stacks.TensorSectionNonvanishing Stacks.ProductFamilyTwist Stacks.SectionProduct in
theorem tpmIso_mulSec (n : ℕ) (t : Γ(tensorPowModule Y N (n : ℤ), ⊤)) (y : Γ(N, ⊤)) :
    Scheme.Modules.Hom.app (Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Y N N' φ (n + 1)).hom ⊤
      (mulSec (a := (n : ℤ)) (b := 1) (c := ((n + 1 : ℕ) : ℤ)) (by push_cast; rfl) t
        ((tensorPowModuleOneIso Y N).inv.app ⊤ y)) =
    mulSec (a := (n : ℤ)) (b := 1) (c := ((n + 1 : ℕ) : ℤ)) (by push_cast; rfl)
      (Scheme.Modules.Hom.app (Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Y N N' φ n).hom ⊤ t)
      ((tensorPowModuleOneIso Y N').inv.app ⊤ (Scheme.Modules.Hom.app φ.hom ⊤ y)) := by
  rw [mulSec_one', mulSec_one', tpmIso_succ_hom]
  exact tensorHom_prodSection _ _ _ _

theorem tpmIso_zero_hom :
    (Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Y N N' φ 0).hom = 𝟙 _ := by
  simp only [Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso]
  exact Iso.hom_inv_id _

theorem tpmIso_one (y : Γ(N, ⊤)) :
    Scheme.Modules.Hom.app (Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Y N N' φ 1).hom ⊤
      ((tensorPowModuleOneIso Y N).inv.app ⊤ y) =
    (tensorPowModuleOneIso Y N').inv.app ⊤ (Scheme.Modules.Hom.app φ.hom ⊤ y) := by
  have h1 : (Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Y N N' φ 1).hom =
      𝟙_ Y.Modules ◁ φ.hom := by
    have := tpmIso_succ_hom N N' φ 0
    rw [tpmIso_zero_hom] at this
    rw [← MonoidalCategory.id_tensorHom]
    exact this
  have h2 : (tensorPowModuleOneIso Y N).inv ≫ (𝟙_ Y.Modules ◁ φ.hom) =
      φ.hom ≫ (tensorPowModuleOneIso Y N').inv :=
    (leftUnitor_inv_naturality φ.hom).symm
  rw [h1]
  have := congrArg (fun m => Scheme.Modules.Hom.app m ⊤ y) h2
  simpa [Scheme.Modules.Hom.comp_app] using this

open Stacks.TensorSectionNonvanishing Stacks.ProductFamilyTwist Stacks.SectionProduct in
theorem unitMul_eq_whisker {F G : Y.Modules} (e : 𝟙_ Y.Modules ⟶ F) (f : 𝟙_ Y.Modules ⟶ G) :
    unitMul e f = f ≫ (λ_ G).inv ≫ e ▷ G := by
  rw [unitMul_eq_mulLeft, mulLeft]

open Stacks.TensorSectionNonvanishing Stacks.ProductFamilyTwist Stacks.SectionProduct in
theorem mulSections_one (n : ℕ) (t : Γ(tensorPowModule Y N (n : ℤ), ⊤)) (y : Γ(N, ⊤)) :
    Stacks.AlgebraicGeometry.ProjChartFromRatios.mulSections N (n := n) (m := 1) t
      ((tensorPowModuleOneIso Y N).inv.app ⊤ y) = prodSection t y := by
  unfold Stacks.AlgebraicGeometry.ProjChartFromRatios.mulSections prodSection
  rw [unitMul_eq_whisker]
  have hy : y = globalSection Y N (unitOfSection N y) := (globalSection_unitOfSection N y).symm
  have h1 : (tensorPowModuleOneIso Y N).inv.app ⊤ y =
      globalSection Y _ (unitOfSection N y ≫ (λ_ N).inv) := by
    rw [globalSection_comp]
    exact congrArg (fun z => (tensorPowModuleOneIso Y N).inv.app ⊤ z) hy
  rw [h1]
  show (Stacks.GradedSections.mulMap (Stacks.AlgebraicGeometry.ProjChartFromRatios.secOf N t) 0 ▷ N).app ⊤
      (globalSection Y _ (unitOfSection N y ≫ (λ_ N).inv)) = _
  rw [← globalSection_comp]
  rfl

theorem ptpm_app {Y' : Scheme.{u}} (g : Y' ⟶ Y) (n : ℕ) (x : Γ(tensorPowModule Y N (n : ℤ), ⊤)) :
    Scheme.Modules.Hom.app (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso g N n).hom ⊤
      (pullbackGlobalSections g _ x) =
    Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullSection g N n x := by
  have h0 : (KLOS.Link.LP.natPowIso N n).inv = 𝟙 _ := rfl
  have := KLOS.Gen.cmp_pullbackGlobalSections g N n x
  unfold KLOS.Gen.cmp at this
  rw [h0] at this
  simp only [CategoryTheory.Functor.map_id, Scheme.Modules.Hom.id_app,
    ConcreteCategory.id_apply,
    Stacks.AlgebraicGeometry.ProjChartSectionPullback.pullbackNatTensorPowIso_inv] at this
  have a1 : ∀ z, Scheme.Modules.Hom.app ((Scheme.Modules.pullback g).map
      (𝟙 (tensorPowModule Y N (n : ℤ)))) ⊤ z = z := fun z => by
    rw [(Scheme.Modules.pullback g).map_id]; rfl
  have a2 : ∀ z, Scheme.Modules.Hom.app (𝟙 (tensorPowModule Y N (n : ℤ))) ⊤ z = z :=
    fun z => rfl
  exact (congrArg _ (a1 _).symm).trans (this.trans (congrArg _ (a2 x)))

theorem ptpm_one_hom {Y' : Scheme.{u}} (g : Y' ⟶ Y) :
    (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso g N 1).hom =
      (Stacks.RelativeVeryAmple.pullbackPowOneIso g N).hom :=
  Stacks.AlgebraicGeometry.PullbackTensorPowInt.intIso_one_eq g N

theorem ptpm_one_app {Y' : Scheme.{u}} (g : Y' ⟶ Y) (y : Γ(N, ⊤)) :
    Scheme.Modules.Hom.app (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso g N 1).hom ⊤
      (pullbackGlobalSections g _ ((tensorPowModuleOneIso Y N).inv.app ⊤ y)) =
    (tensorPowModuleOneIso Y' ((Scheme.Modules.pullback g).obj N)).inv.app ⊤
      (pullbackGlobalSections g N y) := by
  rw [ptpm_one_hom]
  have h1 : Scheme.Modules.Hom.app ((Scheme.Modules.pullback g).map
      (tensorPowModuleOneIso Y N).hom) ⊤
      (pullbackGlobalSections g _ ((tensorPowModuleOneIso Y N).inv.app ⊤ y)) =
      pullbackGlobalSections g N y := by
    rw [← Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality]
    congr 1
    exact Scheme.Modules.app_inv_app (tensorPowModuleOneIso Y N).symm ⊤ y
  show Scheme.Modules.Hom.app (tensorPowModuleOneIso Y' ((Scheme.Modules.pullback g).obj N)).inv ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullback g).map (tensorPowModuleOneIso Y N).hom) ⊤ _) = _
  exact congrArg _ h1

open Stacks.TensorSectionNonvanishing Stacks.ProductFamilyTwist Stacks.SectionProduct in
theorem ptpm_mulSec {Y' : Scheme.{u}} (g : Y' ⟶ Y) (n : ℕ)
    (t : Γ(tensorPowModule Y N (n : ℤ), ⊤)) (y : Γ(N, ⊤)) :
    Scheme.Modules.Hom.app (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso g N (n + 1)).hom ⊤
      (pullbackGlobalSections g _
        (mulSec (a := (n : ℤ)) (b := 1) (c := ((n + 1 : ℕ) : ℤ)) (by push_cast; rfl) t
          ((tensorPowModuleOneIso Y N).inv.app ⊤ y))) =
    mulSec (a := (n : ℤ)) (b := 1) (c := ((n + 1 : ℕ) : ℤ)) (by push_cast; rfl)
      (Scheme.Modules.Hom.app (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso g N n).hom ⊤
        (pullbackGlobalSections g _ t))
      ((tensorPowModuleOneIso Y' ((Scheme.Modules.pullback g).obj N)).inv.app ⊤
        (pullbackGlobalSections g N y)) := by
  refine (congrArg _ (congrArg _ (mulSec_one' N n t y))).trans ?_
  refine Eq.trans ?_ (mulSec_one' ((Scheme.Modules.pullback g).obj N) n _ _).symm
  have e1 := (mulSections_one N n t y).symm
  have e2 := mulSections_one ((Scheme.Modules.pullback g).obj N) n
    (Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullSection g N n t)
    (pullbackGlobalSections g N y)
  have e3 := Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator.pullSection_mulSections g N
    (n := n) (m := 1) t ((tensorPowModuleOneIso Y N).inv.app ⊤ y)
  have e4 := ptpm_app N g 1 ((tensorPowModuleOneIso Y N).inv.app ⊤ y)
  have e5 := ptpm_one_app N g y
  have e6 := ptpm_app N g (n + 1) (prodSection t y)
  have e7 := ptpm_app N g n t
  rw [e7]
  refine e6.trans ?_
  exact (congrArg _ e1).trans (e3.trans ((congrArg _ (e4.symm.trans e5)).trans e2))

end KLOS.Ji
end
