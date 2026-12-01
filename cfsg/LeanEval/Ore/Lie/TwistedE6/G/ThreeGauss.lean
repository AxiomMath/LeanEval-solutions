module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeRes3

/-!
# ²E₆(3), relative node 1: one-bit refined Gauss step 1 (assembly)

From `three_good` (field-free big cell with the torus bit controlled, via the exact flips of
`ThreeGauss1`, the node-0 pivot of `ThreeRes2` and the node-1 Weyl step): every element has a
conjugate `x * ℓ * y` with `x ∈ NegRadN 1 1`, `ℓ ∈ G1N 1`, `y ∈ RadN 1 1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

include hθ in
/-- **T3-bit.** One-bit refined relative Gauss step 1 for `²E₆(3)` at relative node 1. -/
theorem three_gauss_step1 (hk : Nat.card (fixedFieldE6 θ) = 3) (g : fixedGroup k θ) :
    ∃ kk : fixedGroup k θ, ∃ x ∈ NegRadN k θ (nf 1) 1, ∃ ℓ ∈ G1N k θ (nf 1),
      ∃ y ∈ RadN k θ (nf 1) 1, kk * g * kk⁻¹ = x * ℓ * y := by
  obtain ⟨kk, V, t, u, he, hV, ht, hu⟩ := three_good hθ hk g
  obtain ⟨x, hx, v, hv, rfl⟩ := negDecomp_N (nf 1) hθ V hV
  obtain ⟨w, hw, y, hy, rfl⟩ := posDecomp_N (nf 1) hθ u hu
  refine ⟨kk, x, hx, v * t * w, mul_mem (mul_mem (negLN_le_G1N (nf 1) hv) ht)
    (posLN_le_G1N (nf 1) hw), y, hy, ?_⟩
  rw [he]; group

end CFSG.LeanEval.Ore.TwistedE6Core
