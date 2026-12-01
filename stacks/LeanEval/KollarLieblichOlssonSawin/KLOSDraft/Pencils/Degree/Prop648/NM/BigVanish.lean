module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.BigEuler
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorFirstDifference
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.OverField
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologicalCriterion

set_option maxSynthPendingDepth 3

/-!
# Serre vanishing for twists of a direct image from a closed subscheme

Let `j : Z ⟶ Y` be a closed immersion into a proper `k`-scheme and `L` invertible on `Y` whose
pullback to `Z` is ample.  Then `H^i(Y, (j_* 𝒪_Z) ⊗ L^m) = 0` for `i > 0`, `m ≫ 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter
open Stacks.SheafOfModules.Invertible
  (tensorPower tensorPower_zero tensorPower_isInvertible tensorProductIso
    tensorPowerCoherence)

universe u

namespace KLOS.P648.NM.Big

open AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

/-- Serre vanishing in the `cohomologyOverField` spelling (from the proof of `0BJ8`). -/
theorem exists_isZero_cohomology_tensorPower {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple X L) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ r : ℕ, 0 < r →
      IsZero (cohomologyOverField k f
          (tensorPower X.presheaf X.ringCatSheaf.2 L (m : ℤ)) r) := by
  have hunit : (SheafOfModules.unit X.ringCatSheaf : X.Modules).IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k f
  obtain ⟨N, hN⟩ :=
    Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple L f hL
      (SheafOfModules.unit X.ringCatSheaf) hunit
  refine ⟨N, fun n hn r hr => ?_⟩
  have h := hN n r hn hr
  have hiso : ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
        ((SheafOfModules.unit X.ringCatSheaf))).obj
        ((tensorPower X.toRingedSpace.presheaf (structureSheafRing X.toRingedSpace).property L
        (n : ℤ)))) : X.Modules) ≅
      tensorPower X.presheaf X.ringCatSheaf.2 L (n : ℤ) :=
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor X.presheaf X.ringCatSheaf.2 _
  have h2 : IsZero (((SheafOfModules.evaluation X.ringCatSheaf
      (op (⊤ : X.Opens))).rightDerived r).obj
        (tensorPower X.presheaf X.ringCatSheaf.2 L (n : ℤ))) :=
    IsZero.of_iso h (((SheafOfModules.evaluation X.ringCatSheaf
      (op (⊤ : X.Opens))).rightDerived r).mapIso hiso.symm)
  exact (ModuleCat.restrictScalars
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).map_isZero h2

/-- Twisting by the one-element family `(L)`. -/
abbrev tw1 {X : Scheme.{u}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℤ) (F : X.Modules) :
    X.Modules :=
  twistedSheaf F (fun _ : Fin 1 => L) (fun _ => m)

/-- `F ⊗ L^m` for the one-element family is the tensor product with the tensor power. -/
def tw1Iso {X : Scheme.{u}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℤ) (F : X.Modules) :
    tw1 L m F ≅ (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
        (X.ringCatSheaf.2)⟩).obj F).obj (tensorPower X.presheaf X.ringCatSheaf.2 L m)) :=
  Iso.refl _

/-- **Serre vanishing for the twists of the direct image of `𝒪_Z`.**  If `j : Z ⟶ Y` is a closed
immersion into a proper `k`-scheme and `L` is invertible on `Y` with `j^*L` ample, then
`H^r(Y, (j_*𝒪_Z) ⊗ L^m) = 0` for `r > 0` and `m ≫ 0`. -/
theorem exists_isZero_cohomology_tw1_pushforward {k : Type u} [Field k] {Y Z : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (j : Z ⟶ Y) [IsClosedImmersion j] (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hamp : Scheme.Modules.IsAmple Z ((Scheme.Modules.pullback j).obj L)) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ r : ℕ, 0 < r →
      IsZero (cohomologyOverField k f
        (tw1 L (m : ℤ) ((Scheme.Modules.pushforward j).obj
          (SheafOfModules.unit Z.ringCatSheaf))) r) := by
  haveI : SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2
      ((Scheme.Modules.pullback j).obj L) := SheafOfModules.isInvertible_pullback j L
  obtain ⟨N, hN⟩ := exists_isZero_cohomology_tensorPower (j ≫ f)
    ((Scheme.Modules.pullback j).obj L) hamp
  refine ⟨N, fun m hm r hr => ?_⟩
  have h := hN m hm r hr
  refine IsZero.of_iso h ?_
  let X' := twistedSheaf (SheafOfModules.unit Z.ringCatSheaf)
    (fun _ : Fin 1 => (Scheme.Modules.pullback j).obj L) (fun _ => (m : ℤ))
  let e1 : X' ≅ tensorPower Z.presheaf Z.ringCatSheaf.2 ((Scheme.Modules.pullback j).obj L) (m : ℤ) :=
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor Z.presheaf Z.ringCatSheaf.2 _
  exact (cohomologyOverFieldIso k f
      (pushforwardTwistedSheafIso j (fun _ : Fin 1 => L)
        (SheafOfModules.unit Z.ringCatSheaf) (fun _ => (m : ℤ))) r) ≪≫
    (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k j f X' r).symm ≪≫
    cohomologyOverFieldIso k (j ≫ f) e1 r

end KLOS.P648.NM.Big

end
