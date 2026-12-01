module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCB
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OtherRootInvolution

set_option maxSynthPendingDepth 3

/-!
# Helpers for `isIntegral_graphClosure_bc` (irreducibility of a flat base change)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji.BC

/-- If `g : Y ⟶ X'` is flat, `X'` irreducible, `W ⊆ X'` a nonempty open and `g⁻¹ W` irreducible,
then `Y` is irreducible: every generic point of `Y` maps to the generic point of `X'`
(flat morphisms are generalizing), hence lies in `g⁻¹ W`, which is dense. -/
theorem irreducibleSpace_of_flat_of_irreducible_preimage {Y X' : Scheme.{u}} (g : Y ⟶ X')
    [Flat g] [IrreducibleSpace X'] (W : X'.Opens) (hW : (W : Set X').Nonempty)
    (hV : IsIrreducible ((g ⁻¹ᵁ W : Y.Opens) : Set Y)) : IrreducibleSpace Y := by
  have hdense : closure ((g ⁻¹ᵁ W : Y.Opens) : Set Y) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨Z, hZ, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (isIrreducible_singleton.closure : IsIrreducible (closure ({y} : Set Y)))
    obtain ⟨y0, hy0⟩ : ∃ y0, IsGenericPoint y0 Z :=
      QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    have hy0y : y0 ⤳ y := hy0.specializes_iff_mem.mpr (hsub (subset_closure rfl))
    obtain ⟨z, hz, hgz⟩ := Flat.generalizingMap g
      (genericPoint_specializes (g y0) : genericPoint X' ⤳ g y0)
    have hzgen : IsGenericPoint z Z := by
      have h1 : Z ⊆ closure ({z} : Set Y) := by
        rw [← hy0.def]; exact closure_minimal (by simpa using hz.mem_closure) isClosed_closure
      exact (hZ.2 (isIrreducible_singleton.closure) h1).antisymm h1
    have hzy : z = y0 := hzgen.eq hy0
    subst hzy
    have hmem : g z ∈ W := by
      rw [hgz]
      exact ((genericPoint_spec X').mem_open_set_iff W.isOpen).mpr (by simpa using hW)
    exact closure_mono (Set.singleton_subset_iff.mpr
      (show z ∈ ((g ⁻¹ᵁ W : Y.Opens) : Set Y) from hmem)) (specializes_iff_mem_closure.mp hy0y)
  have hi : IsIrreducible (Set.univ : Set Y) := hdense ▸ hV.closure
  haveI : PreirreducibleSpace Y := ⟨hi.2⟩
  haveI : Nonempty Y := (Set.nonempty_iff_univ_nonempty.mpr hi.1)
  exact ⟨inferInstance⟩

open Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections in
/-- The morphism to `ℙⁿ_ℤ` attached to a generating pair only depends on the pair up to the
identification of Tag 01NE. -/
theorem toProjectiveSpaceAtUniverse_of_isomorphic {Y : Scheme.{u}} {n : ℕ}
    {t t' : GeneratingTuple Y n} (h : Isomorphic t t') :
    toProjectiveSpaceAtUniverse t.coord t.generates =
      toProjectiveSpaceAtUniverse t'.coord t'.generates :=
  eq_of_isPinned (isPinned_of_isomorphic h
    (fun i => ι_toProjectiveSpaceAtUniverse t.coord t.generates i))
    (fun i => ι_toProjectiveSpaceAtUniverse t'.coord t'.generates i)

open Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections in
theorem toProjectiveSpaceOver_of_isomorphic {Y S : Scheme.{u}} {n : ℕ}
    {t t' : GeneratingTuple Y n} (h : Isomorphic t t') (f : Y ⟶ S) :
    toProjectiveSpaceOver t.coord t.generates f = toProjectiveSpaceOver t'.coord t'.generates f := by
  unfold toProjectiveSpaceOver
  rw [toProjectiveSpaceAtUniverse_of_isomorphic h]

open Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections in
/-- Naturality of `φ_{(L, s)}` for a pair isomorphic to the pullback of a pair. -/
theorem toProjectiveSpaceOver_comp_projectiveSpaceOverMap {X Y S S' : Scheme.{u}} {n : ℕ}
    (t : GeneratingTuple X n) (t' : GeneratingTuple Y n) (f : X ⟶ S) (u : S' ⟶ S) (g : Y ⟶ X)
    (f' : Y ⟶ S') (hsq : g ≫ f = f' ≫ u) (h : Isomorphic t' (pullbackTuple g t)) :
    toProjectiveSpaceOver t'.coord t'.generates f' ≫ projectiveSpaceOverMap n u =
      g ≫ toProjectiveSpaceOver t.coord t.generates f := by
  rw [toProjectiveSpaceOver_of_isomorphic h]
  exact comp_toProjectiveSpaceOver t.coord t.generates f hsq (pullbackTuple g t).generates

/-- The isomorphism of pullbacks induced by an equality of morphisms. -/
def pullbackEqIso {Y X : Scheme.{u}} {a b : Y ⟶ X} (h : a = b) (L : X.Modules) :
    (Scheme.Modules.pullback a).obj L ≅ (Scheme.Modules.pullback b).obj L :=
  eqToIso (by rw [h])

theorem pullbackEqIso_app {Y X : Scheme.{u}} {a b : Y ⟶ X} (h : a = b) (L : X.Modules)
    (s : Γ(L, ⊤)) :
    Scheme.Modules.Hom.app (pullbackEqIso h L).hom ⊤ (pullbackGlobalSections a L s) =
      pullbackGlobalSections b L s := by
  subst h
  rfl

open Stacks.ProjectiveSpaceModuli Stacks.ProjectiveFromSections in
/-- Two ways of pulling back a pair along a commuting square give isomorphic pairs. -/
theorem isomorphic_pullbackTuple_square {X Z U V : Scheme.{u}} {n : ℕ} (L : X.Modules)
    (s : Fin (n + 1) → Γ(L, ⊤)) (π : Z ⟶ X) (ι₀ : U ⟶ X) (ι₁ : V ⟶ Z) (r : V ⟶ U)
    (h : r ≫ ι₀ = ι₁ ≫ π)
    (inst0 : Stacks.Ample.IsInvertibleModule U ((Scheme.Modules.pullback ι₀).obj L))
    (inst1 : Stacks.Ample.IsInvertibleModule V
      ((Scheme.Modules.pullback ι₁).obj ((Scheme.Modules.pullback π).obj L)))
    (hs₀ : Stacks.ProjectiveFromSections.GeneratesStalks
      (fun i => pullbackGlobalSections ι₀ L (s i)))
    (hs₁ : Stacks.ProjectiveFromSections.GeneratesStalks
      (fun i => pullbackGlobalSections ι₁ ((Scheme.Modules.pullback π).obj L)
        (pullbackGlobalSections π L (s i)))) :
    Isomorphic
      (⟨(Scheme.Modules.pullback ι₁).obj ((Scheme.Modules.pullback π).obj L), inst1,
        fun i => pullbackGlobalSections ι₁ ((Scheme.Modules.pullback π).obj L)
          (pullbackGlobalSections π L (s i)), hs₁⟩ : GeneratingTuple V n)
      (pullbackTuple r
        (⟨(Scheme.Modules.pullback ι₀).obj L, inst0,
          fun i => pullbackGlobalSections ι₀ L (s i), hs₀⟩ : GeneratingTuple U n)) := by
  let e1 := (Scheme.Modules.pullbackComp ι₁ π).app L
  let e3 := (Scheme.Modules.pullbackComp r ι₀).app L
  refine ⟨e1 ≪≫ pullbackEqIso h.symm L ≪≫ e3.symm, fun i => ?_⟩
  have F1 : Scheme.Modules.Hom.app e1.hom ⊤ (pullbackGlobalSections ι₁
      ((Scheme.Modules.pullback π).obj L) (pullbackGlobalSections π L (s i))) =
      pullbackGlobalSections (ι₁ ≫ π) L (s i) :=
    AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp ι₁ π L (s i)
  have F3 : Scheme.Modules.Hom.app e3.hom ⊤ (pullbackGlobalSections r
      ((Scheme.Modules.pullback ι₀).obj L) (pullbackGlobalSections ι₀ L (s i))) =
      pullbackGlobalSections (r ≫ ι₀) L (s i) :=
    AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp r ι₀ L (s i)
  have F3' : Scheme.Modules.Hom.app e3.inv ⊤ (pullbackGlobalSections (r ≫ ι₀) L (s i)) =
      pullbackGlobalSections r ((Scheme.Modules.pullback ι₀).obj L)
        (pullbackGlobalSections ι₀ L (s i)) := by
    rw [← F3]
    exact congrArg (fun a => Scheme.Modules.Hom.app a ⊤
      (pullbackGlobalSections r ((Scheme.Modules.pullback ι₀).obj L)
        (pullbackGlobalSections ι₀ L (s i)))) e3.hom_inv_id
  have key : ∀ x, Scheme.Modules.Hom.app (e1 ≪≫ pullbackEqIso h.symm L ≪≫ e3.symm).hom ⊤ x =
      Scheme.Modules.Hom.app e3.inv ⊤ (Scheme.Modules.Hom.app (pullbackEqIso h.symm L).hom ⊤
        (Scheme.Modules.Hom.app e1.hom ⊤ x)) := fun x => rfl
  refine (key _).trans ?_
  show Scheme.Modules.Hom.app e3.inv ⊤ (Scheme.Modules.Hom.app (pullbackEqIso h.symm L).hom ⊤
    (Scheme.Modules.Hom.app e1.hom ⊤ (pullbackGlobalSections ι₁ ((Scheme.Modules.pullback π).obj L)
        (pullbackGlobalSections π L (s i))))) = _
  rw [F1, pullbackEqIso_app]
  exact F3'

end KLOS.Ji.BC
