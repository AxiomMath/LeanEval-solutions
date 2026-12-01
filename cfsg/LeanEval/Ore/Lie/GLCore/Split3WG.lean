module

public import LeanEval.Ore.Lie.GLCore.Split3WBase
public import LeanEval.Ore.Lie.GLCore.Split3WNum

/-!
# W-stage, case G (`ρ₊ ≥ 3`): choice of `x₁`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem G_choose_x1 [Finite K] (hK : Nat.card K = 3) [FiniteDimensional K V]
    (hN : 6 ≤ finrank K V) (T M : V →ₗ[K] V)
    (hρp : 3 ≤ finrank K (LinearMap.range T)) (hρm : 2 ≤ finrank K (LinearMap.range M))
    (hKM : finrank K (LinearMap.ker T) ≤ finrank K (LinearMap.range M))
    (c0 : V) (hc : c0 ≠ 0) (r0 : Module.Dual K V) (hr0 : r0 ≠ 0) :
    ∃ x1 : V, T x1 ≠ 0 ∧ M x1 ≠ 0 ∧ r0 x1 ≠ 0 ∧ T x1 ∉ Submodule.span K {c0} ∧
      (finrank K (LinearMap.range T) ≤ 3 → x1 ∉ LinearMap.range T) ∧
      (finrank K (LinearMap.range M) ≤ 3 → x1 ∉ LinearMap.range M) := by
  classical
  haveI : Finite V := Module.finite_of_finite K
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  have hrk' := LinearMap.finrank_range_add_finrank_ker M
  have hNV : Nat.card V = 3 ^ finrank K V := by
    rw [Module.natCard_eq_pow_finrank (K := K), hK]
  have hr0ker : finrank K (LinearMap.ker r0) < finrank K V := by
    have hne : LinearMap.ker r0 ≠ ⊤ := fun h => hr0 (LinearMap.ker_eq_top.1 h)
    exact Submodule.finrank_lt hne
  obtain ⟨E1, hE1, hE1eq⟩ := exists_E1 (LinearMap.range T)
  obtain ⟨E2, hE2, hE2eq⟩ := exists_E1 (LinearMap.range M)
  have hS3 : finrank K ((Submodule.span K {c0}).comap T) ≤ finrank K (LinearMap.ker T) + 1 := by
    have := finrank_comap_le' T (Submodule.span K {c0})
    have h1 : finrank K (Submodule.span K {c0}) = 1 := finrank_span_singleton hc
    omega
  obtain ⟨x1, hx1⟩ := exists_avoid_list (K := K) (V := V)
    [(LinearMap.ker T, 0), (LinearMap.ker M, 0), (LinearMap.ker r0, 0),
      ((Submodule.span K {c0}).comap T, 0), (E1, 0), (E2, 0)] (by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have c0' := card_le_pow hK (LinearMap.ker T) (d := finrank K (LinearMap.ker T)) le_rfl
    have c1' := card_le_pow hK (LinearMap.ker M) (d := finrank K (LinearMap.ker M)) le_rfl
    have c2' := card_le_pow hK (LinearMap.ker r0) (d := finrank K V - 1) (by omega)
    have c3' := card_le_pow hK _ hS3
    have c4' := card_le_pow hK E1 hE1
    have c5' := card_le_pow hK E2 hE2
    have hPa : 27 * 3 ^ finrank K (LinearMap.ker T) ≤ 3 ^ finrank K V := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hPb : 9 * 3 ^ finrank K (LinearMap.ker M) ≤ 3 ^ finrank K V := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hM : 729 ≤ 3 ^ finrank K V := by
      calc 729 = 3 ^ 6 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hN
    have hP2 : 3 ^ finrank K V = 3 * 3 ^ (finrank K V - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hs := pow_succ 3 (finrank K (LinearMap.ker T))
    norm_num at c4' c5'
    rw [hNV]
    omega)
  have h1 := hx1 _ (by simp : ((LinearMap.ker T, (0 : V))) ∈ _)
  have h2 := hx1 _ (by simp : ((LinearMap.ker M, (0 : V))) ∈ _)
  have h3 := hx1 _ (by simp : ((LinearMap.ker r0, (0 : V))) ∈ _)
  have h4 := hx1 _ (by simp : (((Submodule.span K {c0}).comap T, (0 : V))) ∈ _)
  have h5 := hx1 _ (by simp : ((E1, (0 : V))) ∈ _)
  have h6 := hx1 _ (by simp : ((E2, (0 : V))) ∈ _)
  simp only [sub_zero] at h1 h2 h3 h4 h5 h6
  refine ⟨x1, fun h => h1 (LinearMap.mem_ker.2 h), fun h => h2 (LinearMap.mem_ker.2 h),
    fun h => h3 (LinearMap.mem_ker.2 h), h4, fun h => ?_, fun h => ?_⟩
  · rw [← hE1eq h]; exact h5
  · rw [← hE2eq h]; exact h6

end CFSG.LeanEval.Ore.GLCore
