module

public import LeanEval.Ore.Lie.GLNielsen.RegNil2

/-!
# Cyclicity of `N + e_{n-1} r^T` for regular strictly upper triangular `N`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {n : ℕ} [NeZero n] {N : Matrix (Fin n) (Fin n) K}

theorem kap_li (hN : RegUp N) : LinearIndependent K (fun t : Fin n => kap N t) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  obtain ⟨t1, ht1⟩ := hne
  set S : Finset (Fin n) := Finset.univ.filter fun t => c t ≠ 0 with hS
  have hSne : S.Nonempty := ⟨t1, by simp [hS, ht1]⟩
  set t0 := S.min' hSne with ht0
  have ht0S : c t0 ≠ 0 := by
    have := S.min'_mem hSne
    simpa [hS] using this
  have hmin : ∀ t : Fin n, t < t0 → c t = 0 := by
    intro t ht
    by_contra h
    have : t ∈ S := by simp [hS, h]
    exact absurd (S.min'_le t this) (not_le.2 ht)
  have key := congrFun hc ⟨n - 1 - t0.val, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at key
  rw [Finset.sum_eq_single t0] at key
  · exact mul_ne_zero ht0S (kap_lead hN t0.val t0.2) key
  · intro t _ htne
    rcases lt_or_gt_of_ne htne with h | h
    · rw [hmin t h, zero_mul]
    · rw [kap_supp hN t.val ⟨n - 1 - t0.val, by omega⟩ (by simp only; have : t0.val < t.val := h; omega), mul_zero]
  · simp

theorem isCyc_add_vecMulVec (hN : RegUp N) (r : Fin n → K) :
    IsCyc (N + vecMulVec (evec K n) r) (recPoly n (fun t => r ⬝ᵥ kap N t)) := by
  refine isCyc_of_krylov _ n (NeZero.pos n) (by simp) (kap N) _ ?_ (kap_n hN) (kap_li hN)
  intro t _
  rw [Matrix.add_mulVec, ← kap_succ, Matrix.vecMulVec_mulVec, kap_zero, op_smul_eq_smul]

end CFSG.LeanEval.Ore.GLNielsen
