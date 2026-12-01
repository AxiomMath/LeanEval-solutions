module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Defs
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.PointsComparison.Basic
public import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamily
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount

set_option maxSynthPendingDepth 3

/-!
# Node G-R2-PTS: rational points of the scheme `projOf W` versus Mathlib's `W.toAffine.Point`

For an elliptic Weierstrass curve `W` over a field `K`, the `K`-points of the projective plane cubic
`projOf W` over `K` are the affine solutions plus the point at infinity, i.e. Mathlib's
`W.toAffine.Point` (which includes `0`). Tools: StacksDraft `Stacks/WeierstrassCubicCharts.lean`,
`Stacks/WeierstrassCubicPoints.lean` (`specPoint`, `coordOf`), `fieldValuedPointsEquiv`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ModuliEllipticCurves.Weierstrass Stacks.EtaleCohomology

namespace RamanujanPetersson

/-- **Node G-R2-PTS.** -/
theorem natCard_fieldValuedPoints_projectionOf {K : Type} [Field K] [Fintype K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nat.card (fieldValuedPoints (projectionOf W) K) = Nat.card W.toAffine.Point :=
  (Nat.card_congr (Equiv.ofBijective _ (PtsCmp.toPts_bijective W W.isUnit_Δ.ne_zero))).symm

end RamanujanPetersson
