module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Lift6410.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.FibreCartier
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

set_option maxSynthPendingDepth 3

/-!
# Sorried leaves for `fibre_restriction_mult` (book 6.4.12, node RC)

Both leaves are consequences of *generic smoothness in characteristic zero*
(Hartshorne III.10.7 / Stacks 056U) applied to the rational map `X ⇢ C` of the pencil, with `C` the
smooth projective curve with function field `F` (`F` is algebraically closed in `K(X)`, so the
generic fibre is geometrically integral):

* (G1, now proved in `FibreMultOne.lean` as `FM1.finite_multiple_fibres_proof`): all but finitely
  many vertical `y` have `fibreMult F y = 1`.
* `exists_reduced_trace` (G2): if `Z = closure {z}` (of dimension `s + 1`) lies in no vertical divisor
  and meets the base locus in codimension `≥ 2`, then `Z → C` is dominant on its smooth locus;
  its complement `T ⊂ Z` is a proper closed subset, and the components of `T` of dimension `s`
  either dominate `C` (so have fibres of dimension `s - 1`) or lie in finitely many fibres. Hence
  for all but finitely many places, every component `W` of `Z ∩ fibre` (dimension `s`) is
  generically a point of the smooth locus, where the fibre is reduced:
  `𝒪_{Z,w} / (g)` is a field for `g` a uniformiser of the base curve.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Lift6410.RL

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

end KLOS.Lift6410.RL

end
