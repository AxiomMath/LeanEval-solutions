module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Conn.Core
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Conn.Normal
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.SmoothProperCurveCriteria
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.CartesianSquare
public import StacksFrontier.AlgebraicGeometry.AmplePullback.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleLimit.Basic

set_option maxSynthPendingDepth 3

/-!
# `r = 1`: geometric connectedness of an ample divisor (book 10.2.3 for `r = 1`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Limits Stacks.Chow

universe u

namespace KLOS.Bertini.Conn

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The base change to the algebraic closure. -/
abbrev gbar : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

theorem geometricallyConnected_zeroScheme_of_ample' [IsProper f] [IsNormal X]
    (hX : GeometricallyIrreducible f) {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L]
    (hL : Scheme.Modules.IsAmple X L) (s : Γ(L, ⊤))
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    GeometricallyConnected ((zeroSchemeOfSection X L s).subschemeι ≫ f) := by
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    ‹Stacks.Ample.IsInvertibleModule X L›
  refine geometricallyConnected_of_connectedSpace_pullback_algebraicClosure k _ ?_
  set π := pullback.fst f (gbar (k := k))
  set f' := pullback.snd f (gbar (k := k))
  have hpb : IsPullback π f' f (gbar (k := k)) := IsPullback.of_hasPullback _ _
  -- the base change `X'`
  have hirr : IrreducibleSpace (pullback f (gbar (k := k)) : Scheme.{u}) :=
    hX.geometrically_irreducibleSpace _ _ _ hpb
  have hnorm : IsNormal (pullback f (gbar (k := k)) : Scheme.{u}) :=
    isNormal_pullback f (AlgebraicClosure k)
  have hdim' : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (pullback f (gbar (k := k)) : Scheme.{u}) := by
    rw [topologicalKrullDim_baseChange k (AlgebraicClosure k) π f' f hpb]
    exact hdim
  haveI : IsProper f' := inferInstance
  haveI : IsAffineHom (gbar (k := k)) := inferInstance
  haveI : IsAffineHom π := by
    show IsAffineHom (pullback.fst f (gbar (k := k)))
    exact isAffineHom_isStableUnderBaseChange.of_isPullback hpb.flip inferInstance
  haveI hinv' : AlgebraicGeometry.SheafOfModules.IsInvertible
      (pullback f (gbar (k := k)) : Scheme.{u}).sheaf.obj
      (pullback f (gbar (k := k)) : Scheme.{u}).ringCatSheaf.property
      ((Scheme.Modules.pullback π).obj L) :=
    Stacks.AlgebraicGeometry.AmpleLimit.algebraicGeometryIsInvertible_pullback π L
  haveI : Stacks.Ample.IsInvertibleModule (pullback f (gbar (k := k)) : Scheme.{u})
      ((Scheme.Modules.pullback π).obj L) := hinv'
  have hamp : Scheme.Modules.IsAmple (pullback f (gbar (k := k)) : Scheme.{u})
      ((Scheme.Modules.pullback π).obj L) := by
    have h1 : Stacks.Ample.IsAmple X L := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).1 hL
    have h2 := Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom π L h1
    exact (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple _ _).2 h2
  have hconn := connectedSpace_zeroScheme_of_normal f' _ hamp
    (AlgebraicGeometry.pullbackGlobalSections π L s) hdim'
  have hsq := Stacks.Divisors.isPullback_zeroSchemePullbackMap π L s
  have hpb3 := hsq.flip.paste_vert hpb
  exact hpb3.isoPullback.schemeIsoToHomeo.connectedSpace_iff.mp hconn

end KLOS.Bertini.Conn

end
