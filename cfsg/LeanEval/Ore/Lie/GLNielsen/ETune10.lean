module

public import LeanEval.Ore.Lie.GLNielsen.ETune9

/-!
# Polynomial bookkeeping for the tuning lemma
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial

variable {K : Type*} [Field K]

theorem recPoly_congr (s : ℕ) {ρ ρ' : ℕ → K} (h : ∀ t, t < s → ρ t = ρ' t) :
    recPoly s ρ = recPoly s ρ' := by
  unfold recPoly
  congr 1
  exact Finset.sum_congr rfl fun t ht => by rw [h t (Finset.mem_range.1 ht)]

theorem recPoly_tau {g : K[X]} (hg : g.Monic) {s : ℕ} (hgd : g.natDegree = s) :
    recPoly s (fun t => - g.coeff (s - 1 - t)) = g := by
  conv_rhs => rw [hg.as_sum, hgd]
  unfold recPoly
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  rw [← Finset.sum_range_reflect (fun i => C (g.coeff i) * X ^ i) s]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp [map_neg]

theorem recPoly_coeff_zero (s : ℕ) (hs : 0 < s) (ρ : ℕ → K) :
    (recPoly s ρ).coeff 0 = - ρ (s - 1) := by
  unfold recPoly
  rw [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow, if_neg (by omega)]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single (s - 1)]
  · simp
  · intro t ht hne
    have := Finset.mem_range.1 ht
    rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

end CFSG.LeanEval.Ore.GLNielsen
