module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.Global
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Serre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.R1Gen.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.R1.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.R1.Ring
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.R1.Ascent

set_option maxSynthPendingDepth 3

/-!
# The three inputs of `bertini_prop_ci` for regularity in codimension one `(R₁)`

* `localSchemeProp_isR1` : `(R₁)` is local and isomorphism invariant (stalks).
* `smoothAscent_isR1` : `(R₁)` ascends along smooth ring maps (regular fibres; Stacks 033Z / 07R4).
* `genericFibre_isR1` : generic fibre theorem for `(R₁)` in characteristic `0`: for a finite type
  algebra `T` over `k[x_ι]` with `(R₁)`, the fibres over the `k`-points of a nonempty open have
  `(R₁)`.  (Generic flatness; over `k`-points regular = smooth in char 0, so the singular locus `Σ` of
  the fibres is the non-smooth locus of `T/k[x]`; codimension of `Σ` in the generic fibre is `≥ 2`;
  dimension of fibres is constant on an open.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.SmoothCI

theorem localSchemeProp_isR1 : LocalSchemeProp IsR1 where
  iso e h := R1.isR1_of_iso e h
  open_ {_} h U := R1.isR1_of_isOpenImmersion U.ι h
  cover h := R1.isR1_of_cover h

theorem smoothAscent_isR1 : SmoothAscent IsR1 := by
  intro A T _ _ _ _ _ hA
  rw [R1.ringProp_isR1_iff] at hA ⊢
  exact R1.hasPropertyRk_one_of_smooth A T hA

theorem genericFibre_isR1 : GenericFibre IsR1 := R1Gen.genericFibre_isR1

end KLOS.Bertini.SmoothCI

end
