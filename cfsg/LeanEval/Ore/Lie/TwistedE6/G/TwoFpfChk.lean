module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfTab
public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitPos1
public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitPos2
public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitNeg1
public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfWitNeg2

/-!
# The four layer-surjectivity statements for `f` (T2-F)

`hsurj_pos1/2`, `hsurj_neg1/2`: for `w = ± wtN (nf 3)` and layer `L ∈ {1, 2}`, `[f, ·]` is onto the root
elements of weight `L` modulo `RFil (L + 1)`, with witnesses in the layer `RFil L`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwoFpf

open CFSG.LieType.Steinberg.TwistedE6 CFSG.LeanEval.Ore.TwistedE6Core
  CFSG.LeanEval.Ore.TrialityD4Core

set_option maxRecDepth 100000 in
theorem tabA_pos1 : TabA 1 1 wPos1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tabB_pos1 : TabB 1 1 wPos1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tabA_pos2 : TabA 1 2 wPos2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tabB_pos2 : TabB 1 2 wPos2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tabA_neg1 : TabA (-1) 1 wNeg1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tabB_neg1 : TabB (-1) 1 wNeg1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tabA_neg2 : TabA (-1) 2 wNeg2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem tabB_neg2 : TabB (-1) 2 wNeg2 := by decide +kernel

variable {k : Type} [Field k] {θ : k →+* k} (E : Emb k) (hFr : ∀ c, θ c = c ^ 2)

theorem wtN3_apply (β : Fin (twistedDatum k θ).rank → ℤ) : wtN (nf 3) β = 1 * β (nf 3) := by
  rw [one_mul]; rfl

theorem negwtN3_apply (β : Fin (twistedDatum k θ).rank → ℤ) :
    (-wtN (nf 3)) β = (-1) * β (nf 3) := by
  rw [neg_one_mul]; rfl

end CFSG.LeanEval.Ore.TwoFpf
