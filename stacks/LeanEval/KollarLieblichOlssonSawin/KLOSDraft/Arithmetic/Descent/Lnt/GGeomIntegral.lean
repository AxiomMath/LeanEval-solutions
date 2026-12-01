module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced
public import StacksFrontier.RingTheory.GeometricallyIntegral.Defs

set_option maxSynthPendingDepth 3

/-!
# `cb` is geometrically integral over an algebraically closed field

For `h : GSetting k Cb U T cb j π` with `k` algebraically closed, the integral scheme `Cb` is
geometrically irreducible (`k` separably closed) and geometrically reduced (`k` perfect) over `k`,
hence `GeometricallyIntegral cb`.  This discharges the hypothesis `[GeometricallyIntegral cb]` of
`GSetting.baseChange` and the glue theorems.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Descent.Lnt.GSetting

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

theorem geometricallyIntegral_of_isAlgClosed (h : GSetting k Cb U T cb j π) [IsAlgClosed k] :
    GeometricallyIntegral cb := by
  haveI := h.cbIntegral
  haveI : GeometricallyReduced cb := geometricallyReduced_of_isReduced cb
  haveI : GeometricallyIrreducible cb :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k Cb cb
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible cb

end KLOS.Descent.Lnt.GSetting

namespace KLOS.Descent.Lnt

/-- Over an algebraically closed field, every domain is geometrically integral
(`Algebra.IsGeometricallyIntegral k S`, i.e. `S ⊗[k] L` is a domain for every field `L ⊇ k`). -/
theorem isGeometricallyIntegral_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k]
    (S : Type u) [CommRing S] [Algebra k S] [IsDomain S] : Algebra.IsGeometricallyIntegral k S := by
  show GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k S)))
  haveI : IsIntegral (Spec (CommRingCat.of S)) := inferInstance
  haveI : GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k S))) :=
    geometricallyReduced_of_isReduced _
  haveI : GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap k S))) :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ _
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

end KLOS.Descent.Lnt

end
