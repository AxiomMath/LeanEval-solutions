module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLevi
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeSrc

/-!
# `SL₂(F₃)` class-product cover with `conjD(-1)`-twists (kernel-checked over `ZMod 3`)

`tw a M = conjD (-1) M` if `a`, else `M`.  The order-6 element `c₁ = [[0,1],[-1,1]]` covers every
`ℓ ≠ -1` as `tw a (P c₁ P⁻¹) · tw b (Q c₁⁻¹ Q⁻¹)`; the order-4 element `[[0,1],[-1,0]]` covers `-1`.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open scoped MatrixGroups

@[expose] def tw {F : Type*} [Field F] (a : Bool) (M : SL(2, F)) : SL(2, F) :=
  if a then conjD (-1 : Fˣ) M else M

set_option maxRecDepth 100000 in
theorem sl2A_zmod : ∀ l : SL(2, ZMod 3), l ≠ -1 → ∃ a b : Bool, ∃ P Q : SL(2, ZMod 3),
    l = tw a (P * srcC1A * P⁻¹) * tw b (Q * srcC1A⁻¹ * Q⁻¹) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sl2B_zmod : ∃ a b : Bool, ∃ P Q : SL(2, ZMod 3),
    (-1 : SL(2, ZMod 3)) = tw a (P * srcC1B * P⁻¹) * tw b (Q * srcC1B⁻¹ * Q⁻¹) := by
  decide +kernel

end CFSG.LeanEval.Ore.TwistedE6Core
