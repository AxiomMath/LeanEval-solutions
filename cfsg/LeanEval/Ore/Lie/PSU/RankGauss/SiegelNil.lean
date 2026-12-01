module

public import Mathlib

/-!
# A `3 × 3` matrix with `N² = 0` is an outer product with `νᵀ n = 0`
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix Module

variable {K : Type} [Field K]

theorem sq_zero_vecMulVec {N : Matrix (Fin 3) (Fin 3) K} (h : N * N = 0) :
    ∃ n ν : Fin 3 → K, N = Matrix.vecMulVec n ν ∧ ν ⬝ᵥ n = 0 := by
  classical
  set f : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := Matrix.toLin' N with hf
  have hff : ∀ w, f (f w) = 0 := by
    intro w
    have := congrArg (fun M => M.mulVec w) h
    simpa [hf, Matrix.mulVec_mulVec] using this
  have hle : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨w, rfl⟩
    exact hff w
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hfin : finrank K (Fin 3 → K) = 3 := by simp
  have h1 : finrank K (LinearMap.range f) ≤ finrank K (LinearMap.ker f) :=
    Submodule.finrank_mono hle
  have h2 : finrank K (LinearMap.range f) ≤ 1 := by omega
  obtain ⟨⟨n, hn⟩, hspan⟩ := (finrank_le_one_iff).1 h2
  have hspan' : ∀ w, ∃ c : K, c • n = f w := by
    intro w
    obtain ⟨c, hc⟩ := hspan ⟨f w, ⟨w, rfl⟩⟩
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  choose c hc using hspan'
  refine ⟨n, fun j => c (Pi.single j 1), ?_, ?_⟩
  · ext i j
    have := congrFun (hc (Pi.single j 1)) i
    simp only [hf, Matrix.toLin'_apply, Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul]
      at this
    simp only [Matrix.vecMulVec_apply]
    rw [mul_comm]
    simpa using this.symm
  · by_cases hn0 : n = 0
    · simp [hn0]
    · have hnker : f n = 0 := hle hn
      have hexp : n = ∑ j, n j • (Pi.single j (1 : K) : Fin 3 → K) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      have hfn : f n = (∑ j, n j * c (Pi.single j 1)) • n := by
        conv_lhs => rw [hexp]
        rw [map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, ← hc (Pi.single j 1), smul_smul, mul_comm]
      rw [hnker] at hfn
      have : ∑ j, n j * c (Pi.single j 1) = 0 := by
        rcases smul_eq_zero.1 hfn.symm with h0 | h0
        · exact h0
        · exact absurd h0 hn0
      simpa [dotProduct, mul_comm] using this

end CFSG.LeanEval.Ore.SUn
