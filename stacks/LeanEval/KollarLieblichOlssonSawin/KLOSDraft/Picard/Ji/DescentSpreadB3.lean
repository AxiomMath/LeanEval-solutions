module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadB2
public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreSectionToolkit

set_option maxSynthPendingDepth 3

/-!
# Transport of global sections along the identification `e`, `eL` (part of `exists_spread_sections`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace KLOS.Ji

/-- Global sections of an invertible module on a proper scheme over a field are finite
dimensional. -/
theorem finiteDimensional_globalSections {X : Scheme.{u}} {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [IsProper f] (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    FiniteDimensional k (Stacks.Bertini.globalSections k f M) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : M.IsCoherent := Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  exact LinearEquiv.finiteDimensional (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k f _).symm

/-- A morphism over `Spec k` pulls the structure constants back to the structure constants. -/
theorem appTop_baseRingHom_of_comp {X Y : Scheme.{u}} {k : Type u} [Field k]
    {f : X ⟶ Spec (.of k)} {f' : Y ⟶ Spec (.of k)} (g : Y ⟶ X) (hg : g ≫ f = f') (c : k) :
    g.appTop (Stacks.Bertini.baseRingHom k f c) = Stacks.Bertini.baseRingHom k f' c := by
  have h : g.appTop (Stacks.Bertini.baseRingHom k f c) =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (g ≫ f).appTop).hom c := rfl
  rw [h, hg]
  rfl

section BaseChange

variable {k₀ k : Type u} [Field k₀] [Field k] [Algebra k₀ k] {X₀ : Scheme.{u}}
  (f₀ : X₀ ⟶ Spec (.of k₀)) (M₀ : X₀.Modules)

theorem appTop_bcProj_baseRingHom (c : k₀) :
    (Lefschetz.bcProj f₀ k).appTop (Stacks.Bertini.baseRingHom k₀ f₀ c) =
      Stacks.Bertini.baseRingHom k (Lefschetz.bcStruct f₀ k) (algebraMap k₀ k c) := by
  have hsq : Lefschetz.bcProj f₀ k ≫ f₀ =
      Lefschetz.bcStruct f₀ k ≫ Spec.map (CommRingCat.ofHom (algebraMap k₀ k)) :=
    pullback.condition
  have h1 : (Lefschetz.bcProj f₀ k).appTop (Stacks.Bertini.baseRingHom k₀ f₀ c) =
      ((Scheme.ΓSpecIso (CommRingCat.of k₀)).inv ≫ (Lefschetz.bcProj f₀ k ≫ f₀).appTop).hom c := rfl
  rw [h1, hsq, Scheme.Hom.comp_appTop]
  have h2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k₀ k))
  have h3 : ((Scheme.ΓSpecIso (CommRingCat.of k₀)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))).appTop ≫
        (Lefschetz.bcStruct f₀ k).appTop).hom c =
      (Lefschetz.bcStruct f₀ k).appTop.hom
        (((Scheme.ΓSpecIso (CommRingCat.of k₀)).inv ≫
          (Spec.map (CommRingCat.ofHom (algebraMap k₀ k))).appTop).hom c) := rfl
  rw [h3, ← h2]
  rfl

/-- The pull-back of global sections along `X₀,k ⟶ X₀` is semilinear over `k₀ → k`. -/
def bcSecₗ : Stacks.Bertini.globalSections k₀ f₀ M₀ →ₛₗ[algebraMap k₀ k]
    Stacks.Bertini.globalSections k (Lefschetz.bcStruct f₀ k) (Lefschetz.bcModule f₀ k M₀) where
  toFun s := Lefschetz.bcSec f₀ k M₀ s
  map_add' x y := map_add (ConcreteCategory.hom (pullbackGlobalSections (Lefschetz.bcProj f₀ k) M₀)) x y
  map_smul' c x := by
    let x' : Γ(M₀, ⊤) := x
    let r : Γ(X₀, ⊤) := Stacks.Bertini.baseRingHom k₀ f₀ c
    have hr : (c • x : Stacks.Bertini.globalSections k₀ f₀ M₀) = (r • x' : Γ(M₀, ⊤)) := rfl
    have key := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul
      (Lefschetz.bcProj f₀ k) M₀ r x'
    show pullbackGlobalSections (Lefschetz.bcProj f₀ k) M₀ (r • x' : Γ(M₀, ⊤)) = _
    rw [key]
    have h := appTop_bcProj_baseRingHom (k := k) f₀ c
    rw [h]
    rfl

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (M : X.Modules)
  (e : Bertini.baseChange f₀ k ≅ X) (he : e.hom ≫ f = Lefschetz.bcStruct f₀ k)
  (eL : (Scheme.Modules.pullback e.hom).obj M ≅ Lefschetz.bcModule f₀ k M₀)

/-- Transport of sections along `e` and `eL`, as a `k`-linear map. -/
def transportₗ : Stacks.Bertini.globalSections k f M →ₗ[k]
    Stacks.Bertini.globalSections k (Lefschetz.bcStruct f₀ k) (Lefschetz.bcModule f₀ k M₀) where
  toFun x := Scheme.Modules.Hom.app eL.hom ⊤ (pullbackGlobalSections e.hom M x)
  map_add' x y := by
    have h1 := map_add (ConcreteCategory.hom (pullbackGlobalSections e.hom M))
      (show Γ(M, ⊤) from x) (show Γ(M, ⊤) from y)
    have h2 := map_add (ConcreteCategory.hom (Scheme.Modules.Hom.app eL.hom ⊤))
      (pullbackGlobalSections e.hom M (show Γ(M, ⊤) from x))
      (pullbackGlobalSections e.hom M (show Γ(M, ⊤) from y))
    exact (congrArg (fun z => Scheme.Modules.Hom.app eL.hom ⊤ z) h1).trans h2
  map_smul' c x := by
    let x' : Γ(M, ⊤) := x
    let r : Γ(X, ⊤) := Stacks.Bertini.baseRingHom k f c
    show Scheme.Modules.Hom.app eL.hom ⊤ (pullbackGlobalSections e.hom M (r • x' : Γ(M, ⊤))) = _
    rw [AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul, Scheme.Modules.Hom.app_smul,
      appTop_baseRingHom_of_comp e.hom he c]
    rfl

theorem bijective_transportₗ : Function.Bijective (transportₗ f₀ M₀ f M e he eL) := by
  have h1 := Stacks.AmpleFibreNeighbourhood.bijective_pullbackGlobalSections_of_isIso e.hom M
  have h2 : Function.Bijective (fun y : Γ((Scheme.Modules.pullback e.hom).obj M, ⊤) =>
      Scheme.Modules.Hom.app eL.hom ⊤ y) := by
    refine ⟨fun x y h => ?_, fun y => ⟨Scheme.Modules.Hom.app eL.inv ⊤ y, ?_⟩⟩
    · exact (Scheme.Modules.app_inv_app eL ⊤ x).symm.trans
        ((congrArg (Scheme.Modules.Hom.app eL.inv ⊤) h).trans (Scheme.Modules.app_inv_app eL ⊤ y))
    · exact Scheme.Modules.app_inv_app eL.symm ⊤ y
  exact h2.comp h1

end BaseChange

end KLOS.Ji

end
