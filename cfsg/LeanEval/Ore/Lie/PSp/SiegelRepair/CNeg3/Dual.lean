module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegAux
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Two independent vectors have a dual pair
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem exists_dual2 (v z : Fin n → K) (hvz : ∀ α β : K, α • v + β • z = 0 → α = 0 ∧ β = 0)
    (e f : K) : ∃ x : Fin n → K, v ⬝ᵥ x = e ∧ z ⬝ᵥ x = f := by
  have hli : LinearIndependent K ![v, z] := LinearIndependent.pair_iff.2 hvz
  have htop := span_flip_eq_top_iff_linearIndependent.2 hli
  have hmem : (![e, f] : Fin 2 → K) ∈ Submodule.span K (Set.range (flip ![v, z])) := by
    rw [htop]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  refine ⟨c, ?_, ?_⟩
  · have := congrFun hc 0
    simpa [dotProduct, flip, mul_comm] using this
  · have := congrFun hc 1
    simpa [dotProduct, flip, mul_comm] using this

/-- A map `x ↦ (ρ·x) v + (τ·x) z` of rank two (`Δ ≠ 0`) is not of the form `x ↦ λ (d·x) c`. -/
theorem not_rank_one (v z : Fin n → K) (hvz : ∀ α β : K, α • v + β • z = 0 → α = 0 ∧ β = 0)
    (ρ1 ρ2 τ1 τ2 : K) (hΔ : ρ1 * τ2 - ρ2 * τ1 ≠ 0) (c d : Fin n → K) (l : K)
    (h : ∀ x : Fin n → K, (((ρ1 • v + ρ2 • z) ⬝ᵥ x) • v + ((τ1 • v + τ2 • z) ⬝ᵥ x) • z) =
      (l * (d ⬝ᵥ x)) • c) : False := by
  obtain ⟨x1, h1v, h1z⟩ := exists_dual2 v z hvz (τ2 / (ρ1 * τ2 - ρ2 * τ1)) (-τ1 / (ρ1 * τ2 - ρ2 * τ1))
  obtain ⟨x2, h2v, h2z⟩ := exists_dual2 v z hvz (-ρ2 / (ρ1 * τ2 - ρ2 * τ1)) (ρ1 / (ρ1 * τ2 - ρ2 * τ1))
  have e1 := h x1
  have e2 := h x2
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, h1v, h1z, h2v, h2z] at e1 e2
  have c1 : ρ1 * (τ2 / (ρ1 * τ2 - ρ2 * τ1)) + ρ2 * (-τ1 / (ρ1 * τ2 - ρ2 * τ1)) = 1 := by
    rw [show ρ1 * (τ2 / (ρ1 * τ2 - ρ2 * τ1)) + ρ2 * (-τ1 / (ρ1 * τ2 - ρ2 * τ1)) =
      (ρ1 * τ2 - ρ2 * τ1) / (ρ1 * τ2 - ρ2 * τ1) by ring]
    exact div_self hΔ
  have c2 : τ1 * (τ2 / (ρ1 * τ2 - ρ2 * τ1)) + τ2 * (-τ1 / (ρ1 * τ2 - ρ2 * τ1)) = 0 := by ring
  have c3 : ρ1 * (-ρ2 / (ρ1 * τ2 - ρ2 * τ1)) + ρ2 * (ρ1 / (ρ1 * τ2 - ρ2 * τ1)) = 0 := by ring
  have c4 : τ1 * (-ρ2 / (ρ1 * τ2 - ρ2 * τ1)) + τ2 * (ρ1 / (ρ1 * τ2 - ρ2 * τ1)) = 1 := by
    rw [show τ1 * (-ρ2 / (ρ1 * τ2 - ρ2 * τ1)) + τ2 * (ρ1 / (ρ1 * τ2 - ρ2 * τ1)) =
      (ρ1 * τ2 - ρ2 * τ1) / (ρ1 * τ2 - ρ2 * τ1) by ring]
    exact div_self hΔ
  rw [c1, c2] at e1
  rw [c3, c4] at e2
  simp only [one_smul, zero_smul, add_zero, zero_add] at e1 e2
  have hv0 : l * (d ⬝ᵥ x1) ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at e1
    have := hvz 1 0 (by rw [e1]; simp)
    exact one_ne_zero this.1
  have key : -(l * (d ⬝ᵥ x2)) / (l * (d ⬝ᵥ x1)) * (l * (d ⬝ᵥ x1)) + l * (d ⬝ᵥ x2) = 0 := by
    rw [div_mul_cancel₀ _ hv0]; ring
  have := hvz (-(l * (d ⬝ᵥ x2)) / (l * (d ⬝ᵥ x1))) 1 (by
    rw [e1, e2]
    rw [smul_smul, one_smul, ← add_smul, key, zero_smul])
  exact one_ne_zero this.2

end CFSG.LeanEval.Ore
