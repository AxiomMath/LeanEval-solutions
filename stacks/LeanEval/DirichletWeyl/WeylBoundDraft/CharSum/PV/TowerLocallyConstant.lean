module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.WeakSerreComap
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekLisse
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleInverseImageUnconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.BaseChangeUnibranch

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Local constancy of the levels of `Rʳ g_! G'` after an arbitrary inverse image

Variant of `Stacks.EtaleCohomology.LAdicSheaf.isFiniteTypeLocallyConstant_lowerShriekTower`:
instead of asking local constancy on the base `W`, we ask it only after the inverse image along
an arbitrary morphism `h : Z ⟶ W` of schemes (weak Serre classes pull back along the exact functor
`h⁻¹`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory.LAdicTower
open Stacks.EtaleCohomology

universe u

namespace DirichletWeylBound.CharSum.PV

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
  {U W : B.Scheme} [IsNoetherian U.1] (g : U ⟶ W)
  [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
  [IsSeparated (B.inclusion.map g)]
  (jg : CompactificationOf (Over.mk (B.inclusion.map g)))

/-- **Dévissage after inverse image.**  If for some `h : Z ⟶ W` every `h⁻¹ Rˢ g_! G'₀` is locally
constant of finite type, then so is every `h⁻¹ Rʳ g_! G'ₘ`. -/
theorem isFiniteTypeLocallyConstant_inverseImage_lowerShriekTower (G : LAdicSheaf B U ℓ)
    {Z : Scheme.{u}} (h : Z ⟶ W.1)
    (h0 : ∀ s : ℤ, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ]
      Z.smallEtaleTopology ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] h).obj
        ((lowerShriekHomology ℤ_[ℓ] (B.inclusion.map g) jg s).obj
        (towerObj (LAdicSheaf.padicTower B U ℓ (LAdicSheaf.flatModel B ℓ G)) 0))))
    (r : ℤ) (m : ℕ) :
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant.{u + 1} ℤ_[ℓ] Z.smallEtaleTopology
      ((etaleModuleInverseImage.{u, 0} ℤ_[ℓ] h).obj
      (towerObj (LAdicSheaf.lowerShriekTower B ℓ g jg G r) m)) := by
  let P0 : ObjectProperty (EtaleModules.{u, 0} ℤ_[ℓ] Z) :=
    Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{u, u + 1, 0}
      Z.smallEtaleTopology ℤ_[ℓ]
  let P : ObjectProperty (EtaleModules.{u, 0} ℤ_[ℓ] W.1) :=
    ObjectProperty.inverseImage P0 (etaleModuleInverseImage.{u, 0} ℤ_[ℓ] h)
  haveI : P.IsWeakSerreClass := isWeakSerreClass_inverseImage _ P0
  let F := LAdicSheaf.flatModel B ℓ G
  exact prop_singleHomology_of_shortExact_tower
    (derivedLowerShriek.{u, 0} (B.inclusion.map g) jg ℤ_[ℓ]) P
    (towerObj (LAdicSheaf.padicTower B U ℓ F))
    (fun n => LAdicSheaf.levelSES B U ℓ F 0 n)
    (fun n => LAdicSheaf.levelSES_shortExact B U ℓ F
      (LAdicSheaf.powExact_etaleLevel_flatModel B ℓ G) 0 n)
    (fun _ => Iso.refl _)
    (fun n => eqToIso (show towerObj (LAdicSheaf.padicTower B U ℓ F) (0 + n + 1) = _ by
      rw [Nat.zero_add]))
    (fun _ => Iso.refl _) h0 m r

end DirichletWeylBound.CharSum.PV
