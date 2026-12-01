module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.BertiniDecomp.Veronese
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Gen.PullbackSecMul
public import StacksFrontier.AlgebraicGeometry.TwistTensor.ThetaSectionMul
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Basic
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartPullbackCotensorator
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTripleFunctorLaws

set_option maxSynthPendingDepth 3

/-!
# Monomials and pullback: the section-level bridge
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Ji.CIA

open Stacks.TensorPowers (natTensorPow)
open Stacks.AlgebraicGeometry.ProjChartFromRatios (mulSections)

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

theorem tensorPowAdd_hom_natCast (n m : ℕ) :
    (Stacks.AmpleEventualGeneration.tensorPowAdd (L := L) (a := (n : ℤ)) (b := (m : ℤ))
      (c := ((n + m : ℕ) : ℤ)) (by push_cast; rfl)).hom =
      Stacks.GradedSections.powAdd L n m :=
  (congrArg Iso.hom
    (AlgebraicGeometry.SheafOfModules.tensorPowAddIso_natCast X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L n m)).trans
    (Stacks.GradedSections.powAddIso_hom L n m)

theorem mulSec_eq_mulSections (n m : ℕ) (u : Γ(tensorPowModule X L (n : ℤ), ⊤))
    (v : Γ(tensorPowModule X L (m : ℤ), ⊤)) :
    KLOS.Ji.mulSec (L₀ := L) (a := (n : ℤ)) (b := (m : ℤ)) (c := ((n + m : ℕ) : ℤ))
      (by push_cast; rfl) u v = mulSections L (n := n) (m := m) u v := by
  unfold KLOS.Ji.mulSec mulSections
  rw [Stacks.GradedSections.mulMap_eq, Stacks.SectionsVanishingOnSubscheme.prodSection_eq_mulLeft_app,
    tensorPowAdd_hom_natCast]
  rfl

open Stacks.AlgebraicGeometry.ProjChartRatioPullback (pullSection pullbackNatTensorPowIso)

theorem comparison_resSec {Z : Scheme.{u}} (ι : Z ⟶ X) (n : ℕ)
    (x : Γ(tensorPowModule X L (n : ℤ), ⊤)) :
    ConcreteCategory.hom ((Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L n).hom.val.app
        (Opposite.op ⊤)) (resSec ι (tensorPowModule X L (n : ℤ)) x) =
      pullSection ι L n x := by
  unfold pullSection
  rw [Stacks.AlgebraicGeometry.ProjChartSectionPullback.pullbackNatTensorPowIso_inv ι L n]
  have h := Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullbackSectionHom_top ι
    (natTensorPow L n) x
  exact congrArg (fun z => ConcreteCategory.hom ((Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso
    ι L n).hom.val.app (Opposite.op ⊤)) z) h.symm

theorem oneIso_eq_unitorPow (Y : Scheme.{u}) (M : Y.Modules) [IsInvertibleModule Y M] :
    tensorPowModuleOneIso Y M = Stacks.AlgebraicGeometry.MorphismToProjUniversal.unitorPow M := rfl

theorem comparison_resSec_one {Z : Scheme.{u}} (ι : Z ⟶ X) (s : Γ(L, ⊤)) :
    ConcreteCategory.hom ((Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L 1).hom.val.app
        (Opposite.op ⊤)) (resSec ι (tensorPowModule X L ((1 : ℕ) : ℤ))
          ((tensorPowModuleOneIso X L).inv.app ⊤ s)) =
      (tensorPowModuleOneIso Z ((Scheme.Modules.pullback ι).obj L)).inv.app ⊤ (resSec ι L s) := by
  rw [comparison_resSec]
  have h := Stacks.AlgebraicGeometry.ProjTripleFunctorLaws.unitorPow_hom_app_pullSection_one ι L
    ((tensorPowModuleOneIso X L).inv.app ⊤ s)
  have h1 : (Stacks.AlgebraicGeometry.MorphismToProjUniversal.unitorPow L).hom.app ⊤
      ((tensorPowModuleOneIso X L).inv.app ⊤ s) = s :=
    KLOS.Gen.app_inv_hom_id_top' (tensorPowModuleOneIso X L) s
  rw [h1, Stacks.AlgebraicGeometry.ProjChartRatioPullback.pullbackSectionHom_top] at h
  have h2 := congrArg (fun z => (tensorPowModuleOneIso Z ((Scheme.Modules.pullback ι).obj L)).inv.app ⊤ z) h
  exact (KLOS.Gen.app_hom_inv_id_top
    (Stacks.AlgebraicGeometry.MorphismToProjUniversal.unitorPow
      ((Scheme.Modules.pullback ι).obj L)) _).symm.trans h2

/-- (compatibility of the pullback comparison with monomials) Every monomial in the restricted
sections `ι^* sᵢ` is the image, under the comparison `ι^*(M^{⊗ d}) ≅ (ι^*M)^{⊗ d}`, of the
restriction of a monomial in `s`. -/
theorem pullbackTensorPow_exists_monomial' {Z : Scheme.{u}} (ι : Z ⟶ X) {N : ℕ}
    (s : Fin (N + 1) → Γ(L, ⊤)) (d : ℕ)
    (u : Γ(tensorPowModule Z ((Scheme.Modules.pullback ι).obj L) (d : ℤ), ⊤))
    (hu : KLOS.Ji.IsMonomial (fun i => resSec ι L (s i)) d u) :
    ∃ u₀ : Γ(tensorPowModule X L (d : ℤ), ⊤), KLOS.Ji.IsMonomial s d u₀ ∧
      u = ConcreteCategory.hom ((Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L d).hom.val.app
        (Opposite.op ⊤)) (resSec ι (tensorPowModule X L (d : ℤ)) u₀) := by
  induction hu with
  | base i =>
    exact ⟨_, KLOS.Ji.IsMonomial.base i, (comparison_resSec_one L ι (s i)).symm⟩
  | @mul n t ht i ih =>
    obtain ⟨t₀, ht₀, htt⟩ := ih
    refine ⟨_, KLOS.Ji.IsMonomial.mul ht₀ i, ?_⟩
    have e1 := mulSec_eq_mulSections L n 1 t₀ ((tensorPowModuleOneIso X L).inv.app ⊤ (s i))
    have e2 := mulSec_eq_mulSections ((Scheme.Modules.pullback ι).obj L) n 1 t
      ((tensorPowModuleOneIso Z ((Scheme.Modules.pullback ι).obj L)).inv.app ⊤ (resSec ι L (s i)))
    refine Eq.trans e2 ?_
    refine Eq.trans ?_ (congrArg (fun z => ConcreteCategory.hom
      ((Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L (n + 1)).hom.val.app
        (Opposite.op ⊤)) (resSec ι (tensorPowModule X L ((n + 1 : ℕ) : ℤ)) z)) e1).symm
    refine Eq.trans ?_ (comparison_resSec L ι (n + 1) _).symm
    refine Eq.trans ?_ (Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator.pullSection_mulSections
      ι L t₀ ((tensorPowModuleOneIso X L).inv.app ⊤ (s i))).symm
    have e3 := comparison_resSec L ι n t₀
    have e4 := comparison_resSec_one L ι (s i)
    rw [comparison_resSec] at e4
    rw [htt, e3]
    exact congrArg₂ _ rfl e4.symm

end KLOS.Ji.CIA

end
