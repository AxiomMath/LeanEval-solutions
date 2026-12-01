module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Conn.Depth
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.GysinZeroSectionDischarge
public import StacksFrontier.AlgebraicGeometry.AmpleSectionConnected.Connected

set_option maxSynthPendingDepth 3

/-!
# Connectedness of an ample divisor on a normal variety (Hartshorne II.7.8, `r = 1`, over `K`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Opposite Stacks.Chow

universe u

namespace KLOS.Bertini.Conn

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

example (L : X.Modules) [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : Γ(L, ⊤)) (hs : s = 0) :
    zeroSchemeOfSection X L s = ⊥ := by
  subst hs
  exact Stacks.Divisors.zeroScheme_zero_eq_bot L

theorem connectedSpace_zeroScheme_of_normal [IsProper f] [IsNormal X] [IrreducibleSpace X]
    (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (hL : Scheme.Modules.IsAmple X L) (s : Γ(L, ⊤))
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    ConnectedSpace (zeroSchemeOfSection X L s).subscheme := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    ‹Stacks.Ample.IsInvertibleModule X L›
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x =>
    haveI := IsNormal.stalk_isDomain x
    inferInstance
  have : IsReduced X := isReduced_of_isReduced_stalk X
  have : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  by_cases hs : s = 0
  · have hbot : zeroSchemeOfSection X L s = ⊥ := by
      subst hs
      exact Stacks.Divisors.zeroScheme_zero_eq_bot L
    rw [hbot]
    have : IsIso (⊥ : X.IdealSheafData).subschemeι := inferInstance
    exact (asIso (⊥ : X.IdealSheafData).subschemeι).schemeIsoToHomeo.symm.connectedSpace_iff.mp inferInstance
  · let t : L.sections := L.val.sectionsMk
      (fun U => L.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s) (by
        intro U V f
        show L.presheaf.map f (L.presheaf.map (homOfLE le_top).op s) =
          L.presheaf.map (homOfLE le_top).op s
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl)
    have heval : t.eval (op ⊤) = s := by
      show L.presheaf.map (𝟙 (op ⊤)) s = s
      simp
    have hreg := AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero L t (by rwa [heval])
    have := Stacks.AmpleSectionConnected.connectedSpace_zeroScheme_of_isAmple K f L hL t hreg
      (two_le_depth_of_closed f hdim)
    rw [← heval]
    exact this

end KLOS.Bertini.Conn

end
