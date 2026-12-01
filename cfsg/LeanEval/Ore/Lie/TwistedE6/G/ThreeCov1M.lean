module

public import LeanEval.Ore.Lie.TwistedE6.G.Cov1Src
public import LeanEval.Ore.Lie.TwistedE6.G.Sl2Cov3Zmod

/-!
# ²E₆(3), node 1: the `SL₂(F₃)` matrix identities for `ThreeCov1` (kernel-checked over `ZMod 3`)
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open scoped MatrixGroups

set_option maxRecDepth 100000 in
/-- every `M ∈ SL₂(3)` is a twisted conjugate of `c₁ d₁` for one of the seven pairs -/
theorem cov1_cover : ∀ M : SL(2, ZMod 3), ∃ i : Fin 7, ∃ a : Bool, ∃ P : SL(2, ZMod 3),
    M = tw a (P * (cov1C i * cov1D i) * P⁻¹) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- `d₁` is a `GL₂(3)`-conjugate of `c₁⁻¹` -/
theorem cov1_partner : ∀ i : Fin 7, ∃ s : Bool, ∃ g : SL(2, ZMod 3),
    cov1D i = tw s (g * (cov1C i)⁻¹ * g⁻¹) := by
  decide +kernel

end CFSG.LeanEval.Ore.TwistedE6Core
