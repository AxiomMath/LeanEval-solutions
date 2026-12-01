module

public import LeanEval.Ore.Lie.GLCore.Split3Defs
public import LeanEval.Ore.Lie.GLCore.Split3Rank
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-!
# From the per-ε condition to the kernel bound (B7), pure linear algebra
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The condition on `G = G_ε` that the rows `ℓ₀, ℓ₁` must satisfy so that `dim (V' ⊓ G) ≤ N − 4`
(`N = finrank V`): `G` is small, or `G` has codimension 3 and some row is nonzero on `G`, or
`G` has codimension 2 and the two rows restricted to `G` are linearly independent. -/
@[expose] def CondG [FiniteDimensional K V] (ℓ : Fin 2 → Module.Dual K V) (G : Submodule K V) : Prop :=
  finrank K ↥G + 4 ≤ finrank K V ∨
  (finrank K ↥G + 3 = finrank K V ∧ ∃ v ∈ G, ∃ i, ℓ i v ≠ 0) ∨
  (finrank K ↥G + 2 = finrank K V ∧
    ∃ v1 ∈ G, ∃ v2 ∈ G, ℓ 0 v1 * ℓ 1 v2 ≠ ℓ 1 v1 * ℓ 0 v2)

/-- `CondG` gives the bound `dim (V' ⊓ G) + 4 ≤ N`. -/
theorem finrank_Vp_inf_of_condG [FiniteDimensional K V] (ℓ : Fin 2 → Module.Dual K V)
    (G : Submodule K V) (h : CondG ℓ G) : finrank K ↥(Vp ℓ ⊓ G) + 4 ≤ finrank K V := by
  set f : V →ₗ[K] (Fin 2 → K) := LinearMap.pi ℓ with hf
  have hker : Vp ℓ = LinearMap.ker f := by
    ext v
    simp [Vp, Submodule.mem_iInf, hf, LinearMap.mem_ker, funext_iff]
  have hfa : ∀ v, f v = fun i => ℓ i v := fun v => rfl
  have hrn := finrank_map_add_inf_ker f G
  rw [hker, inf_comm]
  have hle : finrank K ↥(G ⊓ LinearMap.ker f) ≤ finrank K ↥G := Submodule.finrank_mono inf_le_left
  rcases h with h | ⟨h, v, hv, i, hi⟩ | ⟨h, v1, hv1, v2, hv2, hdet⟩
  · omega
  · have hpos : 0 < finrank K ↥(G.map f) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨f v, Submodule.mem_map_of_mem hv⟩, fun h0 => hi (by
          have := congrFun (congrArg Subtype.val h0) i
          simpa [hfa] using this)⟩
    omega
  · have h2 : 2 ≤ finrank K ↥(G.map f) := by
      let u : Fin 2 → (Fin 2 → K) := ![f v1, f v2]
      have hli : LinearIndependent K u := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have e0 := congrFun hg 0
        have e1 := congrFun hg 1
        simp [u, Fin.sum_univ_two, hfa] at e0 e1
        have d0 : g 0 * (ℓ 0 v1 * ℓ 1 v2 - ℓ 1 v1 * ℓ 0 v2) = 0 := by
          linear_combination (ℓ 1 v2) * e0 - (ℓ 0 v2) * e1
        have d1 : g 1 * (ℓ 0 v1 * ℓ 1 v2 - ℓ 1 v1 * ℓ 0 v2) = 0 := by
          linear_combination (ℓ 0 v1) * e1 - (ℓ 1 v1) * e0
        have hd : ℓ 0 v1 * ℓ 1 v2 - ℓ 1 v1 * ℓ 0 v2 ≠ 0 := sub_ne_zero.mpr hdet
        intro i
        fin_cases i
        · exact (mul_eq_zero.mp d0).resolve_right hd
        · exact (mul_eq_zero.mp d1).resolve_right hd
      have hsp : Submodule.span K (Set.range u) ≤ G.map f := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.mem_map_of_mem hv1
        · exact Submodule.mem_map_of_mem hv2
      have := Submodule.finrank_mono hsp
      rw [finrank_span_eq_card hli] at this
      simpa using this
    omega

end CFSG.LeanEval.Ore.GLCore
