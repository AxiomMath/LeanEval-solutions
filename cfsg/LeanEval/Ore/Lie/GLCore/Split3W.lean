module

public import LeanEval.Ore.Lie.GLCore.Split3Defs
public import LeanEval.Ore.Lie.GLCore.Split3Count
public import LeanEval.Ore.Lie.GLCore.Split3WA
public import LeanEval.Ore.Lie.GLCore.Split3WG3

/-!
# W-stage of `split_three` (paper proof: `SPLIT3_PROOF.md` §3, Prop 3.1)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- **W-stage, case A** (`ρ₊ = 2`): choose `x₁ ∈ ker T ∖ R₊`, then `x₂` outside
`T⁻¹⟨c0⟩ ∪ ker r0 ∪ (R₊ + ⟨x₁⟩)`. -/
theorem w_stage_A [Finite K] (hK : Nat.card K = 3) [FiniteDimensional K V]
    (hN : 6 ≤ finrank K V) (A : V ≃ₗ[K] V)
    (hr : ∀ ε : K, (ε = 1 ∨ ε = -1) → 2 ≤ finrank K (LinearMap.range (shf (A : V →ₗ[K] V) ε)))
    (h2 : finrank K (LinearMap.range (shf (A : V →ₗ[K] V) 1)) = 2)
    (c0 : V) (hc : c0 ≠ 0) (r0 : Module.Dual K V) (hr0 : r0 ≠ 0) :
    ∃ x : Fin 2 → V, WGood A c0 r0 x := by
  exact w_stage_A' hK hN A hr h2 c0 hc r0 hr0

/-- **W-stage, case G** (`ρ₊ ≥ 3`): generic `x₁`, then `x₂` outside the explicit bad set of §3. -/
theorem w_stage_G [Finite K] (hK : Nat.card K = 3) [FiniteDimensional K V]
    (hN : 6 ≤ finrank K V) (A : V ≃ₗ[K] V)
    (hr : ∀ ε : K, (ε = 1 ∨ ε = -1) → 2 ≤ finrank K (LinearMap.range (shf (A : V →ₗ[K] V) ε)))
    (h3 : 3 ≤ finrank K (LinearMap.range (shf (A : V →ₗ[K] V) 1)))
    (c0 : V) (hc : c0 ≠ 0) (r0 : Module.Dual K V) (hr0 : r0 ≠ 0) :
    ∃ x : Fin 2 → V, WGood A c0 r0 x := by
  exact w_stage_G' hK hN A hr h3 c0 hc r0 hr0

theorem w_stage [Finite K] (hK : Nat.card K = 3) [FiniteDimensional K V]
    (hN : 6 ≤ finrank K V) (A : V ≃ₗ[K] V)
    (hr : ∀ ε : K, (ε = 1 ∨ ε = -1) → 2 ≤ finrank K (LinearMap.range (shf (A : V →ₗ[K] V) ε)))
    (c0 : V) (hc : c0 ≠ 0) (r0 : Module.Dual K V) (hr0 : r0 ≠ 0) :
    ∃ x : Fin 2 → V, WGood A c0 r0 x := by
  by_cases h : finrank K (LinearMap.range (shf (A : V →ₗ[K] V) 1)) = 2
  · exact w_stage_A hK hN A hr h c0 hc r0 hr0
  · exact w_stage_G hK hN A hr (by have := hr 1 (Or.inl rfl); omega) c0 hc r0 hr0

end CFSG.LeanEval.Ore.GLCore
