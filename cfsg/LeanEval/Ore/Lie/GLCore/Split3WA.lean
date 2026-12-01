module

public import LeanEval.Ore.Lie.GLCore.Split3WBase

/-!
# W-stage, case A (`ρ₊ = 2`)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem w_stage_A' [Finite K] (hK : Nat.card K = 3) [FiniteDimensional K V]
    (hN : 6 ≤ finrank K V) (A : V ≃ₗ[K] V)
    (hr : ∀ ε : K, (ε = 1 ∨ ε = -1) → 2 ≤ finrank K (LinearMap.range (shf (A : V →ₗ[K] V) ε)))
    (h2 : finrank K (LinearMap.range (shf (A : V →ₗ[K] V) 1)) = 2)
    (c0 : V) (hc : c0 ≠ 0) (r0 : Module.Dual K V) (hr0 : r0 ≠ 0) :
    ∃ x : Fin 2 → V, WGood A c0 r0 x := by
  classical
  haveI : Finite V := Module.finite_of_finite K
  obtain ⟨T, hT⟩ : ∃ T : V →ₗ[K] V, T = shf (A : V →ₗ[K] V) 1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : V →ₗ[K] V, M = shf (A : V →ₗ[K] V) (-1) := ⟨_, rfl⟩
  rw [← hT] at h2
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  have hkT : finrank K (LinearMap.ker T) = finrank K V - 2 := by omega
  have hKR : finrank K (LinearMap.ker T) ≤ finrank K (LinearMap.range M) := by
    rw [hT, hM]; exact Submodule.finrank_mono (ker_one_le_range_neg hK _)
  have hM4 : 4 ≤ finrank K (LinearMap.range M) := by omega
  obtain ⟨x1, hx1K, hx1R⟩ : ∃ x1, x1 ∈ LinearMap.ker T ∧ x1 ∉ LinearMap.range T := by
    by_contra hcon
    push Not at hcon
    have : LinearMap.ker T ≤ LinearMap.range T := fun v hv => hcon v hv
    have := Submodule.finrank_mono this
    omega
  have hx1T : T x1 = 0 := hx1K
  have hx10 : x1 ≠ 0 := fun h => hx1R (h ▸ zero_mem _)
  have hNV : Nat.card V = 3 ^ finrank K V := by
    rw [Module.natCard_eq_pow_finrank (K := K), hK]
  have hr0ker : finrank K (LinearMap.ker r0) < finrank K V := by
    have hne : LinearMap.ker r0 ≠ ⊤ := fun h => hr0 (LinearMap.ker_eq_top.1 h)
    exact Submodule.finrank_lt hne
  have hS0 : finrank K ((Submodule.span K {c0}).comap T) ≤ finrank K V - 1 := by
    have := finrank_comap_le' T (Submodule.span K {c0})
    have h1 : finrank K (Submodule.span K {c0}) = 1 := finrank_span_singleton hc
    omega
  have hS2 : finrank K (LinearMap.range T ⊔ Submodule.span K {x1} : Submodule K V) ≤ 3 := by
    have := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range T) (Submodule.span K {x1})
    have h1 : finrank K (Submodule.span K {x1}) = 1 := finrank_span_singleton hx10
    omega
  obtain ⟨S3, hS3, hS3eq⟩ : ∃ S3 : Submodule K V, finrank K S3 ≤ 4 ∧
      (finrank K (LinearMap.range M) = 4 → S3 = LinearMap.range M) := by
    by_cases h : finrank K (LinearMap.range M) = 4
    · exact ⟨LinearMap.range M, h.le, fun _ => rfl⟩
    · exact ⟨⊥, by simp, fun h' => absurd h' h⟩
  have hP : 3 ^ 5 ≤ 3 ^ (finrank K V - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP2 : 3 ^ finrank K V = 3 * 3 ^ (finrank K V - 1) := by
    rw [← pow_succ']; congr 1; omega
  obtain ⟨x2, hx2⟩ := exists_avoid_list (K := K) (V := V)
    [((Submodule.span K {c0}).comap T, 0), (LinearMap.ker r0, 0),
      ((LinearMap.range T ⊔ Submodule.span K {x1} : Submodule K V), 0), (S3, 0)] (by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have c0' := card_le_pow hK _ hS0
    have c1' := card_le_pow hK (LinearMap.ker r0) (d := finrank K V - 1) (by omega)
    have c2' := card_le_pow hK _ hS2
    have c3' := card_le_pow hK _ hS3
    rw [hNV]
    omega)
  have hx2a : x2 ∉ (Submodule.span K {c0}).comap T := by
    simpa using hx2 ((Submodule.span K {c0}).comap T, 0) (by simp)
  have hx2b : x2 ∉ LinearMap.ker r0 := by simpa using hx2 (LinearMap.ker r0, 0) (by simp)
  have hx2c : x2 ∉ (LinearMap.range T ⊔ Submodule.span K {x1} : Submodule K V) := by
    simpa using hx2 ((LinearMap.range T ⊔ Submodule.span K {x1} : Submodule K V), 0) (by simp)
  have hx2d : x2 ∉ S3 := by simpa using hx2 (S3, 0) (by simp)
  have hTx2 : T x2 ∉ Submodule.span K {c0} := hx2a
  have hTx20 : T x2 ≠ 0 := fun h => hTx2 (h ▸ Submodule.zero_mem _)
  have hr2 : r0 x2 ≠ 0 := fun h => hx2b (LinearMap.mem_ker.2 h)
  -- W ∩ R₊ = 0
  have hWR : ∀ a b : K, a • x1 + b • x2 ∈ LinearMap.range T → a = 0 ∧ b = 0 := by
    intro a b hab
    have hb : b = 0 := by
      by_contra hb
      apply hx2c
      have h1 : b • x2 = (a • x1 + b • x2) - a • x1 := by abel
      have h2 : x2 = b⁻¹ • ((a • x1 + b • x2) - a • x1) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hb, one_smul]
      rw [h2]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hab) ?_)
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    subst hb
    refine ⟨?_, rfl⟩
    by_contra ha
    apply hx1R
    simp only [zero_smul, add_zero] at hab
    have := Submodule.smul_mem _ a⁻¹ hab
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  have hind : LinearIndependent K ![x1, x2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := hWR s t (by rw [hst]; exact zero_mem _)
    exact h0
  have hx2W : x2 ∈ Wsp (K := K) ![x1, x2] := mem_wsp_pair.2 ⟨0, 1, by simp⟩
  have hTW : Tsp (A : V →ₗ[K] V) ![x1, x2] = Submodule.span K {T x2} := by
    rw [tsp_pair, ← hT, hx1T, Submodule.span_insert_zero]
  refine ⟨![x1, x2], ?_⟩
  refine
    { indep := hind
      v2 := ?_
      b3 := ?_
      b6 := ?_
      h3 := ?_
      viab2 := ?_
      viab3 := ?_
      viab4 := ?_
      h2 := ?_ }
  · intro w hw hTw
    rw [← hT] at hTw ⊢
    obtain ⟨a, b, rfl⟩ := mem_wsp_pair.1 hw
    obtain ⟨a', b', h'⟩ := mem_wsp_pair.1 hTw
    have hmem : a' • x1 + b' • x2 ∈ LinearMap.range T := by
      rw [← h']; exact LinearMap.mem_range_self _ _
    have := hWR a' b' hmem
    rw [h', this.1, this.2]; simp
  · exact ⟨1, by simpa [← hT] using hTx20⟩
  · exact ⟨1, by simpa using hr2⟩
  · rw [hTW]
    intro h
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 h
    by_cases hk0 : k = 0
    · subst hk0; exact hc (by simpa using hk.symm)
    · apply hTx2
      have : T x2 = k⁻¹ • c0 := by rw [← hk, smul_smul, inv_mul_cancel₀ hk0, one_smul]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · intro ε hε hρ
    rcases hε with rfl | rfl
    · rw [← hT]
      rw [eq_bot_iff]
      intro w ⟨hw, hwR⟩
      obtain ⟨a, b, rfl⟩ := mem_wsp_pair.1 hw
      have := hWR a b hwR
      rw [this.1, this.2]; simp
    · rw [← hM] at hρ; omega
  · intro ε hε hρ
    rcases hε with rfl | rfl
    · rw [← hT] at hρ; omega
    · rw [← hM] at hρ; omega
  · intro ε hε hρ
    rcases hε with rfl | rfl
    · rw [← hT] at hρ; omega
    · rw [← hM] at hρ
      intro hle
      apply hx2d
      rw [hS3eq hρ, hM]
      exact hle hx2W
  · intro _
    rw [hTW]
    exact finrank_span_singleton hTx20

end CFSG.LeanEval.Ore.GLCore
