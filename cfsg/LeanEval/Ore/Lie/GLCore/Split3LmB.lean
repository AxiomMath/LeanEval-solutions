module

public import LeanEval.Ore.Lie.GLCore.Split3LmA

/-!
# Dimension of `G_ε` under `WGood`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem g_arith (N k ρ w g : ℕ) (hg : g = k + w) (hrn : ρ + k = N) (hw2 : w ≤ 2)
    (h2 : ρ = 2 → w = 0) (h3 : ρ = 3 → w = 0) (h4 : ρ = 4 → w ≤ 1) (hρ : 2 ≤ ρ) :
    g + 2 ≤ N ∧ (g + 2 = N → ρ = 2) := by
  constructor <;> omega

theorem g_facts [FiniteDimensional K V] (A : V ≃ₗ[K] V) (c0 : V) (r0 : Module.Dual K V)
    (x : Fin 2 → V) (hx : WGood A c0 r0 x) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (hρ : 2 ≤ finrank K ↥(LinearMap.range (shf (A : V →ₗ[K] V) ε))) :
    finrank K ↥(Gsp (A : V →ₗ[K] V) ε x) + 2 ≤ finrank K V ∧
      (finrank K ↥(Gsp (A : V →ₗ[K] V) ε x) + 2 = finrank K V →
        finrank K ↥(LinearMap.range (shf (A : V →ₗ[K] V) ε)) = 2) := by
  have hW2 : finrank K ↥(Wsp x : Submodule K V) = 2 := finrank_Wsp_eq x hx.indep
  have hw2 : finrank K ↥((Wsp x : Submodule K V) ⊓ LinearMap.range (shf (A : V →ₗ[K] V) ε)) ≤ 2 :=
    hW2 ▸ Submodule.finrank_mono inf_le_left
  have hw_lt : ¬ (Wsp x : Submodule K V) ≤ LinearMap.range (shf (A : V →ₗ[K] V) ε) →
      finrank K ↥((Wsp x : Submodule K V) ⊓ LinearMap.range (shf (A : V →ₗ[K] V) ε)) ≤ 1 := by
    intro hn
    have hlt : (Wsp x : Submodule K V) ⊓ LinearMap.range (shf (A : V →ₗ[K] V) ε) < Wsp x :=
      lt_of_le_of_ne inf_le_left (fun h => hn (h ▸ inf_le_right))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  exact g_arith _ _ _ _ _ (finrank_Gsp A ε x)
    (LinearMap.finrank_range_add_finrank_ker (shf (A : V →ₗ[K] V) ε)) hw2
    (fun h => by rw [hx.viab2 ε hε h, finrank_bot])
    (fun h => by rw [hx.viab3 ε hε h, finrank_bot])
    (fun h => hw_lt (hx.viab4 ε hε h)) hρ

end CFSG.LeanEval.Ore.GLCore
