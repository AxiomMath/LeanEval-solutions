module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.Global
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Serre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.GenericFibre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.Ascent

set_option maxSynthPendingDepth 3

/-!
# The three inputs of `bertini_prop_ci` for Serre's condition `(S₂)`

* `localSchemeProp_isS2` : `(S₂)` is local and isomorphism invariant (stalks).
* `smoothAscent_isS2` : `(S₂)` ascends along smooth ring maps (smooth ⇒ syntomic ⇒ flat with
  complete intersection fibres; StacksDraft `RingTheory/Serre/FlatAscent.lean`,
  `Descent/LocalProperties/SerreCondition.lean`, Stacks 036A).
* `genericFibre_isS2` : the generic fibre theorem for `(S₂)` (for a finite type algebra `T` over
  `k[x_ι]` with `(S₂)`, the fibres over the `k`-points of a nonempty open have `(S₂)`); proved in
  `S2/GenericFibre.lean` by generic freeness + the generic depth jump `depth T_Q ≥ depth T_ζ + dim (T/ζ)_Q`
  on a dense open of `V(ζ)` (no openness of the `(S_k)` locus of the fibres, EGA IV 12.1.6, is needed).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.SmoothCI

theorem localSchemeProp_isS2 : LocalSchemeProp IsS2 := S2.localSchemeProp_isS2

theorem smoothAscent_isS2 : SmoothAscent IsS2 := fun A T _ _ _ _ _ h =>
  S2.ringProp_isS2_of_smooth A T h

theorem genericFibre_isS2 : GenericFibre IsS2 := S2.genericFibre_isS2_of_depth

end KLOS.Bertini.SmoothCI

end
