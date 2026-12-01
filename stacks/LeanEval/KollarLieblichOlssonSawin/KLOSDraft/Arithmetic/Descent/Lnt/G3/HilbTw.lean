module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.HilbTwist
public import StacksFrontier.AlgebraicGeometry.Algebraization.CoherentTripleTwist

set_option maxSynthPendingDepth 3

/-!
# `f^* (D^{⊗ n}) ≅ (f^* D)^{⊗ n}` for `HI.tw`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian

namespace KLOS.Descent.Lnt.G3

universe u


variable {X S : Scheme.{u}} (g : X ⟶ S) (D : S.Modules)
  [hD : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 D]

theorem tw_eq_tensor (D : S.Modules)
    [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 D] (n : ℤ) :
    KLOS.HI.tw D n = ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨S.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ S.presheaf
        (forget₂ CommRingCat RingCat) S.ringCatSheaf.2⟩).obj
      (SheafOfModules.unit S.ringCatSheaf)).obj
      (Stacks.SheafOfModules.Invertible.tensorPower S.presheaf S.ringCatSheaf.2 D n) := by
  rfl

theorem exists_iso_pullback_tw [hD' : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 ((Scheme.Modules.pullback g).obj D)] (n : ℤ) :
    Nonempty ((Scheme.Modules.pullback g).obj (KLOS.HI.tw D n) ≅
      KLOS.HI.tw ((Scheme.Modules.pullback g).obj D) n) := by
  have h1 : Stacks.Ample.IsInvertibleModule S D :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ D).1 hD
  have h2 : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback g).obj D) :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).1 hD'
  have e1 : _ ≅ _ := Stacks.Algebraization.pullbackTensorPowSchemeIso g D n
  rw [tw_eq_tensor, tw_eq_tensor]
  refine ⟨?_⟩
  refine Stacks.RelativeVeryAmple.pullbackTensorModulesIso g _ _ ≪≫ ?_
  refine ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
        (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).mapIso (Scheme.Modules.pullbackUnitIso g)).app _ ≪≫ ?_
  refine ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
        (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).obj _).mapIso e1

end KLOS.Descent.Lnt.G3

end
