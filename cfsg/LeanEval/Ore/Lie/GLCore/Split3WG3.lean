module

public import LeanEval.Ore.Lie.GLCore.Split3WG2

/-!
# W-stage, case G: assembly
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

theorem w_stage_G' [Finite K] (hK : Nat.card K = 3) [FiniteDimensional K V]
    (hN : 6 ≤ finrank K V) (A : V ≃ₗ[K] V)
    (hr : ∀ ε : K, (ε = 1 ∨ ε = -1) → 2 ≤ finrank K (LinearMap.range (shf (A : V →ₗ[K] V) ε)))
    (h3 : 3 ≤ finrank K (LinearMap.range (shf (A : V →ₗ[K] V) 1)))
    (c0 : V) (hc : c0 ≠ 0) (r0 : Module.Dual K V) (hr0 : r0 ≠ 0) :
    ∃ x : Fin 2 → V, WGood A c0 r0 x := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : V →ₗ[K] V, T = shf (A : V →ₗ[K] V) 1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : V →ₗ[K] V, M = shf (A : V →ₗ[K] V) (-1) := ⟨_, rfl⟩
  have hρm : 2 ≤ finrank K (LinearMap.range M) := by
    rw [hM]; exact hr (-1) (Or.inr rfl)
  rw [← hT] at h3
  have hKM : finrank K (LinearMap.ker T) ≤ finrank K (LinearMap.range M) := by
    rw [hT, hM]; exact Submodule.finrank_mono (ker_one_le_range_neg hK _)
  have hKM' : finrank K (LinearMap.ker M) ≤ finrank K (LinearMap.range T) := by
    rw [hT, hM]; exact Submodule.finrank_mono (ker_neg_le_range_one hK _)
  obtain ⟨x1, hTx1, hMx1, hr1, hc1, hx1p, hx1m⟩ :=
    G_choose_x1 hK hN T M h3 hρm hKM c0 hc r0 hr0
  obtain ⟨x2, hy1, hz, hs5, hE3, hE3', hE4, hE4'⟩ :=
    G_choose_x2 hK hN A T M hT hM h3 hρm hKM hKM' c0 hc x1 hx1p hx1m
  have hAx : ∀ v, A v = T v + v := fun v => by
    rw [hT, shf_apply, one_smul]; abel
  have hMx : ∀ v, M v = A v + v := fun v => by
    rw [hM, shf_apply, neg_smul, one_smul, sub_neg_eq_add]; rfl
  have hx10 : x1 ≠ 0 := fun h => hTx1 (by rw [h, map_zero])
  have hTx1sp : T x1 ∉ Submodule.span K {x1} := by
    intro h
    obtain ⟨c, hcx⟩ := Submodule.mem_span_singleton.1 h
    rcases field3_cases hK c with rfl | rfl | rfl
    · apply hTx1; rw [← hcx]; simp
    · apply hMx1
      rw [one_smul] at hcx
      rw [hMx, hAx, ← hcx]
      exact three_smul_zero hK x1
    · apply hx10
      rw [neg_smul, one_smul] at hcx
      apply A.injective
      rw [hAx, ← hcx]; simp
  have hx2sp : x2 ∉ Submodule.span K {x1} := fun h =>
    hy1 (Submodule.span_mono (by simp) h)
  have hsplit : ∀ y : V, T y ∈ Submodule.span K {x1} → False → False := fun _ _ h => h
  have hind : LinearIndependent K ![x1, x2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have ht : t = 0 := by
      by_contra ht
      apply hx2sp
      have : x2 = (-(t⁻¹ * s)) • x1 := by
        have h1 : t • x2 = -(s • x1) := eq_neg_of_add_eq_zero_right hst
        calc x2 = t⁻¹ • (t • x2) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = _ := by rw [h1, smul_neg, smul_smul, neg_smul]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    subst ht
    simp only [zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.1 hst).resolve_right hx10, rfl⟩
  have hTW : Tsp (A : V →ₗ[K] V) ![x1, x2] = Submodule.span K {T x1, T x2} := by
    rw [tsp_pair, ← hT]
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
  · -- v2
    intro w hw hTw
    rw [← hT] at hTw ⊢
    obtain ⟨a, b, rfl⟩ := mem_wsp_pair.1 hw
    obtain ⟨a', b', hab'⟩ := mem_wsp_pair.1 hTw
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero, map_smul] at hab' ⊢
      by_cases ha : a = 0
      · simp [ha]
      exfalso
      have hT1 : T x1 = (a⁻¹ * a') • x1 + (a⁻¹ * b') • x2 := by
        calc T x1 = a⁻¹ • (a • T x1) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = _ := by rw [hab', smul_add, smul_smul, smul_smul]
      by_cases hq : a⁻¹ * b' = 0
      · apply hTx1sp
        rw [hT1, hq, zero_smul, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · apply hy1
        have hx2eq : x2 = (a⁻¹ * b')⁻¹ • (T x1 - (a⁻¹ * a') • x1) := by
          rw [hT1, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hq, one_smul]
        rw [hx2eq]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp)) ?_)
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exfalso
      obtain ⟨y, hy⟩ : ∃ y, y = x2 + (b⁻¹ * a) • x1 := ⟨_, rfl⟩
      have hx2y : x2 = y - (b⁻¹ * a) • x1 := by rw [hy]; abel
      have hwy : a • x1 + b • x2 = b • y := by
        rw [hy, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hb, one_mul, add_comm]
      rw [hwy, map_smul] at hab'
      obtain ⟨p, hp⟩ : ∃ p, p = b⁻¹ * a' - b⁻¹ * b' * (b⁻¹ * a) := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q, q = b⁻¹ * b' := ⟨_, rfl⟩
      have hTy : T y = p • x1 + q • y := by
        calc T y = b⁻¹ • (b • T y) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
          _ = b⁻¹ • (a' • x1 + b' • x2) := by rw [hab']
          _ = _ := by
            rw [hx2y, hp, hq]
            module
      have hz' := hz (b⁻¹ * a)
      rw [← hy] at hz'
      rcases field3_cases hK q with hq0 | hq1 | hq2
      · apply hz'.1
        show T y ∈ Submodule.span K {x1}
        rw [hTy, hq0, zero_smul, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · apply hz'.2.1
        show M y ∈ Submodule.span K {x1}
        rw [hMx, hAx, hTy, hq1, one_smul]
        have : p • x1 + y + y + y = p • x1 + (y + y + y) := by abel
        rw [this, three_smul_zero hK, add_zero]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · apply hz'.2.2
        have hAy : A y = p • x1 := by
          rw [hAx, hTy, hq2]; simp
        have : y = A.symm (p • x1) := by rw [← hAy, A.symm_apply_apply]
        rw [this, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · exact ⟨0, by simpa [← hT] using hTx1⟩
  · exact ⟨0, by simpa using hr1⟩
  · -- h3
    rw [hTW]
    intro h
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 h
    by_cases hb : b = 0
    · subst hb
      simp only [zero_smul, add_zero] at hab
      have ha : a ≠ 0 := fun ha => hc (by rw [← hab, ha, zero_smul])
      apply hc1
      have : T x1 = a⁻¹ • c0 := by rw [← hab, smul_smul, inv_mul_cancel₀ ha, one_smul]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · apply hs5
      show T x2 ∈ Submodule.span K {c0, T x1}
      have : T x2 = b⁻¹ • c0 + (-(b⁻¹ * a)) • T x1 := by
        rw [← hab, smul_add, smul_smul, smul_smul]
        simp [hb]
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · -- viab2
    intro ε hε hρ
    rcases hε with rfl | rfl
    · rw [← hT] at hρ ⊢
      refine wsp_inf_bot _ x1 x2 (wr_zero _ x1 x2 (hx1p (by omega)) (hE3 (by omega)))
    · rw [← hM] at hρ ⊢
      refine wsp_inf_bot _ x1 x2 (wr_zero _ x1 x2 (hx1m (by omega)) (hE4 (by omega)))
  · -- viab3
    intro ε hε hρ
    rcases hε with rfl | rfl
    · rw [← hT] at hρ ⊢
      refine wsp_inf_bot _ x1 x2 (wr_zero _ x1 x2 (hx1p (by omega)) (hE3 (by omega)))
    · rw [← hM] at hρ ⊢
      refine wsp_inf_bot _ x1 x2 (wr_zero _ x1 x2 (hx1m (by omega)) (hE4 (by omega)))
  · -- viab4
    intro ε hε hρ
    have hx2W : x2 ∈ Wsp (K := K) ![x1, x2] := mem_wsp_pair.2 ⟨0, 1, by simp⟩
    rcases hε with rfl | rfl
    · rw [← hT] at hρ ⊢
      exact fun hle => hE3' hρ (hle hx2W)
    · rw [← hM] at hρ ⊢
      exact fun hle => hE4' hρ (hle hx2W)
  · intro h; rw [← hT] at h; omega

end CFSG.LeanEval.Ore.GLCore
