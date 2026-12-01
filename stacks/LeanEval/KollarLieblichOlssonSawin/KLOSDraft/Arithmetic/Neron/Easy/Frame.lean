module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.TGeom
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.IntegralDivisorPicardGeneration
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionPullback

set_option maxSynthPendingDepth 3

/-!
# A global frame of a trivial invertible module (helper for N1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron

/-- A trivial invertible module `M` has a global section whose germ is a stalk basis at every
point. -/
theorem exists_global_frame {Y : Scheme.{u}} (M : Y.Modules)
    (hM : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf M)
    (h0 : Y.picardClass M hM = 0) :
    ∃ n : Γ(M, ⊤), ∀ y : Y,
      Stacks.Divisors.IsStalkBasis M y (M.presheaf.germ ⊤ y trivial n) := by
  have hMinv : AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj
      Y.ringCatSheaf.property M := hM
  have hres : Stacks.Ample.IsInvertibleModule (Scheme.Opens.toScheme (⊤ : Y.Opens))
      (M.restrict (⊤ : Y.Opens).ι) :=
    Stacks.NormMapInvertible.isInvertibleModule_restrict M ⊤
  have hres' : Stacks.SheafOfModules.IsInvertible (Scheme.Opens.toScheme (⊤ : Y.Opens)).presheaf
      (Scheme.Opens.toScheme (⊤ : Y.Opens)).ringCatIsSheaf (M.restrict (⊤ : Y.Opens).ι) :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hres
  have hclass : Scheme.picardClass (Scheme.Opens.toScheme (⊤ : Y.Opens))
      (M.restrict (⊤ : Y.Opens).ι) hres' = 0 := by
    have h1 : Stacks.SheafOfModules.pullbackPicardClass (⊤ : Y.Opens).ι M hM = 0 := by
      exact (Stacks.SheafOfModules.pullbackPicardHom_picardClass (⊤ : Y.Opens).ι M hM).symm.trans
        ((congrArg (Stacks.SheafOfModules.pullbackPicardHom (⊤ : Y.Opens).ι) h0).trans (map_zero _))
    refine Eq.trans ?_ h1
    exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr
      ⟨(Scheme.Modules.restrictFunctorIsoPullback (⊤ : Y.Opens).ι).app M⟩
  obtain ⟨e0⟩ := (Scheme.picardClass_eq_zero_iff _ _ hres').1 hclass
  let e : M.over (⊤ : Y.Opens) ≅ _root_.SheafOfModules.unit (Y.ringCatSheaf.over (⊤ : Y.Opens)) :=
    Stacks.AlgebraicGeometry.TwistMapsInvertible.overIsoUnitOfRestrictIsoUnit M ⊤ e0
  exact ⟨(Stacks.Divisors.frameSections Y M e).symm 1, fun y =>
    Stacks.ChernCap42.isStalkBasis_germ_frameSections M e y trivial⟩

end KLOS.Neron

end
