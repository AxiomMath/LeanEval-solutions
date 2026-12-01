module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Bridge.EndIndex
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.LocalTate
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import LeanEval.RamanujanPetersson.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separable

set_option maxSynthPendingDepth 3

/-!
# Waterhouse L11, geometric layer: points over `Ω = F̄`, the action of `Hom`, geometric kernels

For curves `W, W'` over a finite field `F` and `Ω = AlgebraicClosure F`, `GeomPt W` is the group
`W(Ω)`, `Hom.act α` is the action of `α : Hom W W'` on `Ω`-points (the point map of the base
change `α_Ω`), and `Isogeny.geomKer φ = ker (φ_Ω)(Ω)`. All statements of node L11 are phrased with
these (as in node L10′, `exists_generator_torsion`).
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Waterhouse

open TauCeti TauCeti.Isogeny

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `W(Ω)`, `Ω = F̄`. -/
abbrev GeomPt (W : WeierstrassCurve F) : Type _ :=
  (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point

variable [DecidableEq (AlgebraicClosure F)]

/-- The action of `α ∈ Hom(W, W')` on `Ω`-points, as an additive map. -/
def act {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (α : Hom W.toAffine W'.toAffine) : GeomPt W →+ GeomPt W' :=
  (α.map (algebraMap F (AlgebraicClosure F))).pointMapHom

/-- The geometric kernel of an isogeny: the `Ω`-points it kills. -/
def geomKer {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (φ : Isogeny W.toAffine W'.toAffine) : AddSubgroup (GeomPt W) :=
  (act (Hom.ofIsogeny φ)).ker

end RamanujanPetersson.Waterhouse
