module

public import LeanEval.Ore.Lie.GLCore.Split3Lm
public import LeanEval.Ore.Lie.GLCore.Split3W

/-!
# GLCore: the case `q = 3`

`exists_adm`: for `|K| = 3` and `N ≥ 6`, existence of the abstract biorthogonal data needed by the splitting argument.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Abstract existence of the biorthogonal data (`N ≥ 6`, `q = 3`). -/
theorem exists_adm [Finite K] (hK : Nat.card K = 3) [FiniteDimensional K V]
    (hN : 6 ≤ finrank K V) (A : V ≃ₗ[K] V)
    (hr : ∀ ε : K, (ε = 1 ∨ ε = -1) → 2 ≤ finrank K (LinearMap.range (shf (A : V →ₗ[K] V) ε)))
    (c0 : V) (hc : c0 ≠ 0) (r0 : Module.Dual K V) (hr0 : r0 ≠ 0) :
    ∃ (x : Fin 2 → V) (ℓ : Fin 2 → Module.Dual K V), Adm (A : V →ₗ[K] V) c0 r0 x ℓ := by
  obtain ⟨x, hx⟩ := w_stage hK hN A hr c0 hc r0 hr0
  obtain ⟨ℓ, hℓ⟩ := lm_stage hK hN A hr c0 r0 x hx
  exact ⟨x, ℓ, hℓ⟩

end CFSG.LeanEval.Ore.GLCore
