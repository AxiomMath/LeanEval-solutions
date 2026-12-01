module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.GorensteinDualizingInvertible
public import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.Regular
public import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.CohenMacaulay
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.CohenMacaulay
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeCurveDimension

set_option maxSynthPendingDepth 3

/-!
# The dualizing module of a regular proper surface is invertible

Mirrors `isInvertible_dualizingSheafOverField_of_isGorenstein` (the curve case, Tag 0BS6) in
dimension `d`: stalkwise `ω_{Y,y} ≅ 𝒪_{Y,y}` because `Y` is Gorenstein and `ω` has full support.
-/

attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.HI

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k))

theorem isInvertible_dualizingModule_of_gorenstein [IsProper g] (hG : IsGorenstein Y)
    (hequi : TopologicalSpace.Equidimensional Y) (d : ℕ) (hd : topologicalKrullDim Y = d) :
    SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (Stacks.Duality.dualizingModule g) := by
  have hcm := AlgebraicGeometry.isCohenMacaulay_of_isGorenstein Y
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  have hK := Stacks.Duality.isDualizingComplex_relativeDualizingComplex_of_isProper g
  have hcoh := (Stacks.Duality.relativeDualizingModule_isCoherent_cohenMacaulay_supp_of_isProper
    g hcm hequi)
  have hstalk : ∀ x : Y, Nonempty ((Stacks.ModuleSkyscraper.modulesStalkFunctor Y x).obj
      (Stacks.Duality.dualizingModule g) ≅
      ModuleCat.of (Y.presheaf.stalk x) (Y.presheaf.stalk x)) := by
    intro x
    obtain ⟨n, hz, ⟨e⟩⟩ := Stacks.Duality.exists_stalk_homology_concentrated_free_of_isGorensteinLocalRing
      hK x (hG.isGorensteinLocalRing x)
    have hn : n = -(ENat.toNat ((topologicalKrullDim Y).getD 0) : ℤ) := by
      by_contra hne
      have hz' := hz (-(ENat.toNat ((topologicalKrullDim Y).getD 0) : ℤ)) (Ne.symm hne)
      have hnt := (_root_.SheafOfModules.mem_supp_iff_nontrivial_stalk _ x).mp
        (hcoh.2.2 ▸ Set.mem_univ x)
      exact not_nontrivial_iff_subsingleton.mpr (ModuleCat.isZero_iff_subsingleton.mp hz') hnt
    subst hn
    exact ⟨e⟩
  have hfl := AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_of_forall_stalk_basis _
    hcoh.1 1 fun x => (Module.Basis.singleton (Fin 1) (Y.presheaf.stalk x)).map
      (Iso.toLinearEquiv (hstalk x).some).symm
  exact Stacks.ModuleDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one Y _ hfl

end KLOS.HI

end
