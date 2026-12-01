module

public import LeanEval.Ore.Lie.GLCore.Split3Rank3
public import LeanEval.Ore.Lie.GLCore.Split3Dual
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Facts used in the Lm-stage: dimensions of `G_ε`, the sum of ranks, detection of `W`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem two_ne_zero_of_card_three [Finite K] (hK : Nat.card K = 3) : (2 : K) ≠ 0 := by
  intro h2
  have h3 : (3 : K) = 0 := by
    have := card_nsmul_eq_zero' (G := K) (x := 1)
    rw [hK] at this
    simpa using this
  have : (1 : K) = 0 := by
    calc (1 : K) = 3 - 2 := by norm_num
      _ = 0 := by rw [h3, h2]; simp
  exact one_ne_zero this

theorem finrank_Wsp_eq [FiniteDimensional K V] (x : Fin 2 → V) (hx : LinearIndependent K x) :
    finrank K ↥(Wsp x : Submodule K V) = 2 := by
  show finrank K ↥(Submodule.span K (Set.range x)) = 2
  rw [finrank_span_eq_card hx]
  simp

theorem W_detect (x : Fin 2 → V) (ℓ : Fin 2 → Module.Dual K V)
    (hb1 : ∀ i j, ℓ i (x j) = if i = j then 1 else 0) (hx : LinearIndependent K x) :
    ∀ w ∈ (Wsp x : Submodule K V), (∀ i, ℓ i w = 0) → w = 0 := by
  intro w hw h
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
  have hc : ∀ i, c i = 0 := by
    intro i
    have := h i
    rw [map_sum] at this
    simp only [map_smul, hb1, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    rw [Finset.sum_ite_eq] at this
    simpa using this
  have : c = 0 := funext hc
  simp [this]

theorem TW_kill (A : V →ₗ[K] V) (x : Fin 2 → V) (ℓ : Fin 2 → Module.Dual K V)
    (hb2 : ∀ i j, ℓ i (shf A 1 (x j)) = 0) :
    ∀ t ∈ Tsp A x, ∀ i, ℓ i t = 0 := by
  rintro _ ⟨w, hw, rfl⟩ i
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
  rw [map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul, map_smul, hb2]
  simp

/-- Sum of the ranks of `A - 1` and `A + 1` is at least `N` (char ≠ 2). -/
theorem rank_sum_ge [Finite K] (hK : Nat.card K = 3) [FiniteDimensional K V] (A : V ≃ₗ[K] V) :
    finrank K V ≤ finrank K ↥(LinearMap.range (shf (A : V →ₗ[K] V) 1)) +
      finrank K ↥(LinearMap.range (shf (A : V →ₗ[K] V) (-1))) := by
  have h2 := two_ne_zero_of_card_three (K := K) hK
  have hle : LinearMap.ker (shf (A : V →ₗ[K] V) 1) ≤ LinearMap.range (shf (A : V →ₗ[K] V) (-1)) := by
    intro v hv
    have hv' : A v - v = 0 := by simpa [shf] using hv
    refine ⟨(2 : K)⁻¹ • v, ?_⟩
    have hAv : A v = v := sub_eq_zero.mp hv'
    simp only [shf, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, map_smul, hAv]
    rw [neg_one_smul, sub_neg_eq_add, ← two_smul K v, smul_smul, inv_mul_cancel₀ h2, one_smul]
  have h1 := Submodule.finrank_mono hle
  have h3 := LinearMap.finrank_range_add_finrank_ker (shf (A : V →ₗ[K] V) 1)
  omega

end CFSG.LeanEval.Ore.GLCore
