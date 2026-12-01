module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.CommPoints

set_option maxSynthPendingDepth 3

/-!
# Base change of a group object and the Yoneda isomorphism

`Hom(T, g^* J) ≅ Hom(g_! T, J)` as presheaves of groups.  Kept in its own (light) file: the
instance search for `(Over.pullback g).Monoidal` is slow under the heavy Picard imports.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory

universe u

namespace KLOS.AV

variable {S S' : Scheme.{u}} (g : S' ⟶ S)

/-- The base change `g^* J` of a group object. -/
def pullbackGrp (J : Grp (Over S)) : Grp (Over S') := (Over.pullback g).mapGrp.obj J

/-- `Hom(T, g^* J) ≅ Hom(g_! T, J)` as presheaves of groups. -/
def yonedaPullbackIso (J : Grp (Over S)) :
    yonedaGrp.obj (pullbackGrp g J) ≅ (Over.map g).op ⋙ yonedaGrp.obj J :=
  NatIso.ofComponents
    (fun T => MulEquiv.toGrpIso
      { toEquiv := ((Over.mapPullbackAdj g).homEquiv T.unop J.X).symm
        map_mul' := fun a b => KLOS.MordellWeil.Weak.Spreading.homEquiv_pullback_mul g J.X T.unop a b })
    (by
      intro T U a
      refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
      exact (Over.mapPullbackAdj g).homEquiv_naturality_left_symm a.unop x)


end KLOS.AV

end
