module

public import LeanEval.Ore.Lie.GLCore.Split3WG

/-!
# W-stage, case G: choice of `x₂`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem pw_eq (a ρ N : ℕ) (h : a + ρ = N) : 3 ^ ρ * 3 ^ a = 3 ^ N := by
  rw [← pow_add]; congr 1; omega

theorem pw_le (a ρ N : ℕ) (h : a + ρ ≤ N) : 3 ^ ρ * 3 ^ a ≤ 3 ^ N := by
  rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1600000 in
theorem G_choose_x2 [Finite K] (hK : Nat.card K = 3) [FiniteDimensional K V]
    (hN : 6 ≤ finrank K V) (A : V ≃ₗ[K] V) (T M : V →ₗ[K] V)
    (hT : T = shf (A : V →ₗ[K] V) 1) (hM : M = shf (A : V →ₗ[K] V) (-1))
    (hρp : 3 ≤ finrank K (LinearMap.range T)) (hρm : 2 ≤ finrank K (LinearMap.range M))
    (hKM : finrank K (LinearMap.ker T) ≤ finrank K (LinearMap.range M))
    (hKM' : finrank K (LinearMap.ker M) ≤ finrank K (LinearMap.range T))
    (c0 : V) (hc : c0 ≠ 0) (x1 : V)
    (hx1p : finrank K (LinearMap.range T) ≤ 3 → x1 ∉ LinearMap.range T)
    (hx1m : finrank K (LinearMap.range M) ≤ 3 → x1 ∉ LinearMap.range M) :
    ∃ x2 : V, x2 ∉ Submodule.span K {x1, T x1} ∧
      (∀ c : K, x2 + c • x1 ∉ (Submodule.span K {x1}).comap T ∧
        x2 + c • x1 ∉ (Submodule.span K {x1}).comap M ∧
        x2 + c • x1 ∉ Submodule.span K {A.symm x1}) ∧
      x2 ∉ (Submodule.span K {c0, T x1}).comap T ∧
      (finrank K (LinearMap.range T) ≤ 3 →
        x2 ∉ (LinearMap.range T ⊔ Submodule.span K {x1} : Submodule K V)) ∧
      (finrank K (LinearMap.range T) = 4 → x2 ∉ LinearMap.range T) ∧
      (finrank K (LinearMap.range M) ≤ 3 →
        x2 ∉ (LinearMap.range M ⊔ Submodule.span K {x1} : Submodule K V)) ∧
      (finrank K (LinearMap.range M) = 4 → x2 ∉ LinearMap.range M) := by
  classical
  haveI : Finite V := Module.finite_of_finite K
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  have hrk' := LinearMap.finrank_range_add_finrank_ker M
  have hNV : Nat.card V = 3 ^ finrank K V := by
    rw [Module.natCard_eq_pow_finrank (K := K), hK]
  obtain ⟨E3, hE3, hE3a, hE3b⟩ := exists_E2 (LinearMap.range T) x1
  obtain ⟨E4, hE4, hE4a, hE4b⟩ := exists_E2 (LinearMap.range M) x1
  -- dimension bounds
  have hZ1 : finrank K ((Submodule.span K {x1}).comap T) ≤ finrank K (LinearMap.ker T) + 1 := by
    have := finrank_comap_le' T (Submodule.span K {x1})
    have := finrank_span_single_le_w (K := K) x1
    omega
  have hZ1' : finrank K (LinearMap.range T) ≤ 3 →
      finrank K ((Submodule.span K {x1}).comap T) ≤ finrank K (LinearMap.ker T) := fun h =>
    Submodule.finrank_mono (comap_span_le_ker T x1 (hx1p h))
  have hZ2 : finrank K ((Submodule.span K {x1}).comap M) ≤ finrank K (LinearMap.ker M) + 1 := by
    have := finrank_comap_le' M (Submodule.span K {x1})
    have := finrank_span_single_le_w (K := K) x1
    omega
  have hZ2' : finrank K (LinearMap.range M) ≤ 3 →
      finrank K ((Submodule.span K {x1}).comap M) ≤ finrank K (LinearMap.ker M) := fun h =>
    Submodule.finrank_mono (comap_span_le_ker M x1 (hx1m h))
  have hZ3 : finrank K (Submodule.span K {A.symm x1}) ≤ 1 := finrank_span_single_le_w _
  have hS5 : finrank K ((Submodule.span K {c0, T x1}).comap T) ≤ finrank K (LinearMap.ker T) + 2 := by
    have := finrank_comap_le' T (Submodule.span K {c0, T x1})
    have := s3_finrank_span_pair_le (K := K) c0 (T x1)
    omega
  have hS1 : finrank K (Submodule.span K {x1, T x1}) ≤ 2 := s3_finrank_span_pair_le _ _
  obtain ⟨ρp, hρpdef⟩ : ∃ ρp, ρp = finrank K (LinearMap.range T) := ⟨_, rfl⟩
  obtain ⟨ρm, hρmdef⟩ : ∃ ρm, ρm = finrank K (LinearMap.range M) := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a, a = finrank K (LinearMap.ker T) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b, b = finrank K (LinearMap.ker M) := ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = finrank K V := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ := exists_avoid_list (K := K) (V := V)
    [(Submodule.span K {x1, T x1}, 0),
     ((Submodule.span K {x1}).comap T, (-(0 : K)) • x1),
     ((Submodule.span K {x1}).comap M, (-(0 : K)) • x1),
     (Submodule.span K {A.symm x1}, (-(0 : K)) • x1),
     ((Submodule.span K {x1}).comap T, (-(1 : K)) • x1),
     ((Submodule.span K {x1}).comap M, (-(1 : K)) • x1),
     (Submodule.span K {A.symm x1}, (-(1 : K)) • x1),
     ((Submodule.span K {x1}).comap T, (-(-1 : K)) • x1),
     ((Submodule.span K {x1}).comap M, (-(-1 : K)) • x1),
     (Submodule.span K {A.symm x1}, (-(-1 : K)) • x1),
     ((Submodule.span K {c0, T x1}).comap T, 0), (E3, 0), (E4, 0)] (by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have k1 := card_le_pow hK _ hS1
    have k2 := card_le_pow hK _ hZ3
    have k5 := card_le_pow hK _ hS5
    have k6 := card_le_pow hK E3 hE3
    have k7 := card_le_pow hK E4 hE4
    have z1 : Nat.card ((Submodule.span K {x1}).comap T) ≤ 3 * 3 ^ a := by
      have := card_le_pow hK _ hZ1; rw [hadef, pow_succ] at *; omega
    have z1' : ρp = 3 → Nat.card ((Submodule.span K {x1}).comap T) ≤ 3 ^ a := by
      intro h
      exact card_le_pow hK _ (by rw [hadef]; exact hZ1' (by omega))
    have z2 : Nat.card ((Submodule.span K {x1}).comap M) ≤ 3 * 3 ^ b := by
      have := card_le_pow hK _ hZ2; rw [hbdef, pow_succ] at *; omega
    have z2' : ρm ≤ 3 → Nat.card ((Submodule.span K {x1}).comap M) ≤ 3 ^ b := by
      intro h
      exact card_le_pow hK _ (by rw [hbdef]; exact hZ2' (by omega))
    have hN6 : 6 ≤ N := by omega
    have hM : 729 ≤ 3 ^ N := by
      calc 729 = 3 ^ 6 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hN6
    have hap : a + ρp = N := by omega
    have ham : b + ρm = N := by omega
    have hKM2 : a ≤ ρm := by omega
    have hKM3 : b ≤ ρp := by omega
    have e1 := pw_eq a ρp N hap
    have e2 := pw_eq b ρm N ham
    have m1 : 3 ^ a ≤ 3 ^ ρm := Nat.pow_le_pow_right (by norm_num) hKM2
    have m2 : 3 ^ b ≤ 3 ^ ρp := Nat.pow_le_pow_right (by norm_num) hKM3
    have l5p : 5 ≤ ρp → 243 * 3 ^ a ≤ 3 ^ N := fun h => by
      have := pw_le a 5 N (by omega)
      norm_num at this; exact this
    have l5m : 5 ≤ ρm → 243 * 3 ^ b ≤ 3 ^ N := fun h => by
      have := pw_le b 5 N (by omega)
      norm_num at this; exact this
    have num := G_x2_num (3 ^ N) N (3 ^ a) (3 ^ b) (Nat.card ((Submodule.span K {x1}).comap T))
      (Nat.card ((Submodule.span K {x1}).comap M)) ρp ρm hM hN6 (by omega) (by omega)
      (by omega)
      (fun h => by rw [h] at e1; norm_num at e1; omega)
      (fun h => by rw [h] at e1; norm_num at e1; omega)
      l5p
      (fun h => by rw [h] at e2; norm_num at e2; omega)
      (fun h => by rw [h] at e2; norm_num at e2; omega)
      (fun h => by rw [h] at e2; norm_num at e2; omega)
      l5m
      (fun h => by rw [h] at m1; norm_num at m1; omega)
      (fun h => by rw [h] at m1; norm_num at m1; omega)
      (fun h => by rw [h] at m1; norm_num at m1; omega)
      (fun h => by rw [h] at m2; norm_num at m2; omega)
      (fun h => by rw [h] at m2; norm_num at m2; omega)
      z1 z1' z2 z2' rfl
    have hs5 : Nat.card ((Submodule.span K {c0, T x1}).comap T) ≤ 9 * 3 ^ a := by
      have := card_le_pow hK _ hS5
      rw [← hadef, pow_add] at this
      omega
    norm_num at k1 k2 k6 k7
    rw [hNV, ← hNdef]
    omega)
  have hmem : ∀ p ∈ [(Submodule.span K {x1, T x1}, (0 : V))], x2 - p.2 ∉ p.1 := fun p hp =>
    hx2 p (by simp at hp ⊢; tauto)
  have g1 := hx2 (Submodule.span K {x1, T x1}, 0) (by simp)
  have g5 := hx2 ((Submodule.span K {c0, T x1}).comap T, 0) (by simp)
  have g6 := hx2 (E3, 0) (by simp)
  have g7 := hx2 (E4, 0) (by simp)
  simp only [sub_zero] at g1 g5 g6 g7
  refine ⟨x2, g1, ?_, g5, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [show x2 + c • x1 = x2 - (-c) • x1 by simp [sub_eq_add_neg]]
    rcases field3_cases hK c with rfl | rfl | rfl
    · exact ⟨hx2 ((Submodule.span K {x1}).comap T, (-(0 : K)) • x1) (by simp), hx2 ((Submodule.span K {x1}).comap M, (-(0 : K)) • x1) (by simp), hx2 (Submodule.span K {A.symm x1}, (-(0 : K)) • x1) (by simp)⟩
    · exact ⟨hx2 ((Submodule.span K {x1}).comap T, (-(1 : K)) • x1) (by simp), hx2 ((Submodule.span K {x1}).comap M, (-(1 : K)) • x1) (by simp), hx2 (Submodule.span K {A.symm x1}, (-(1 : K)) • x1) (by simp)⟩
    · exact ⟨hx2 ((Submodule.span K {x1}).comap T, (-(-1 : K)) • x1) (by simp), hx2 ((Submodule.span K {x1}).comap M, (-(-1 : K)) • x1) (by simp), hx2 (Submodule.span K {A.symm x1}, (-(-1 : K)) • x1) (by simp)⟩
  · intro h; rw [← hE3a (by omega)]; exact g6
  · intro h; rw [← hE3b (by omega)]; exact g6
  · intro h; rw [← hE4a (by omega)]; exact g7
  · intro h; rw [← hE4b (by omega)]; exact g7

end CFSG.LeanEval.Ore.GLCore
