module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Linear independence of the rows of the monic arrangement

The forms of the monic arrangement are `x₀` and `ℓ_α = α^t x₀ + ∑_{j<t} α^j x_{j+1}`; their
coefficient vectors are `monicRow t α` and `e₀`.  Any `≤ t + 1` of the rows `monicRow t (a i)`
(`a` injective) are independent, and any `≤ t` of them together with `e₀`.
(Vandermonde; the first lemma is the argument of `LocalModel.linearIndependent_vandermonde_rows`.)
-/

@[expose] public section

namespace ChowlaDraft
namespace LocalModel

variable {k : Type*} [Field k]

/-- Vandermonde: the vectors `(a_i^j)_{j<t}` of at most `t` distinct elements are independent. -/
theorem linearIndependent_vandermonde_rows' {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → k)
    (ha : Function.Injective a) (t : ℕ) (hcard : Fintype.card ι ≤ t) :
    LinearIndependent k (fun i : ι => fun j : Fin t => a i ^ (j : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i0
  set P : Polynomial k := ∏ i ∈ Finset.univ.erase i0, (Polynomial.X - Polynomial.C (a i)) with hP
  have hdeg : P.natDegree < t := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i0⟩
    simp only [Finset.card_univ]
    omega
  have key : ∑ i, c i * P.eval (a i) = 0 := by
    have h1 : ∀ i, P.eval (a i) = ∑ j ∈ Finset.range t, P.coeff j * a i ^ j := fun i =>
      Polynomial.eval_eq_sum_range' hdeg _
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := congrFun hc ⟨j, Finset.mem_range.1 hj⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    calc ∑ i, c i * (P.coeff j * a i ^ j) = P.coeff j * ∑ i, c i * a i ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_eq_single i0] at key
  · have hne : P.eval (a i0) ≠ 0 := by
      rw [hP, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.2 fun h => (Finset.mem_erase.1 hi).1 (ha h).symm
    exact (mul_eq_zero.1 key).resolve_right hne
  · intro i _ hi
    have : P.eval (a i) = 0 := by
      rw [hP, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩) (by simp)
    rw [this, mul_zero]
  · simp

/-- The coefficient vector of `ℓ_α = α^t x₀ + ∑_{j<t} α^j x_{j+1}` on `k^{t+1}`. -/
def monicRow (t : ℕ) (α : k) : Fin (t + 1) → k :=
  Fin.cons (α ^ t) (fun j : Fin t => α ^ (j : ℕ))

/-- Any `≤ t + 1` of the vectors `monicRow t (a i)` (`a` injective) are independent: they are a
coordinate permutation of the Vandermonde rows `(a_i^j)_{j ≤ t}`. -/
theorem linearIndependent_monicRow {ι : Type*} [Fintype ι] (a : ι → k)
    (ha : Function.Injective a) (t : ℕ) (hcard : Fintype.card ι ≤ t + 1) :
    LinearIndependent k (fun i : ι => monicRow t (a i)) := by
  classical
  have hV := linearIndependent_vandermonde_rows' a ha (t + 1) hcard
  let e : Fin (t + 1) ≃ Fin (t + 1) :=
    ⟨fun j => if h : (j : ℕ) = 0 then Fin.last t else ⟨j - 1, by omega⟩,
     fun j => if h : (j : ℕ) = t then 0 else ⟨j + 1, by omega⟩,
     fun j => by
       by_cases h : (j : ℕ) = 0
       · simp [h, Fin.ext_iff]
       · simp only [h, dif_neg, not_false_eq_true]
         ext
         have := j.2
         split_ifs <;> simp_all <;> omega,
     fun j => by
       by_cases h : (j : ℕ) = t
       · simp [h, Fin.ext_iff]
       · simp only [h, dif_neg, not_false_eq_true]
         ext
         have := j.2
         split_ifs <;> simp_all <;> omega⟩
  have key : (fun i : ι => monicRow t (a i)) =
      (LinearMap.funLeft k k e) ∘ (fun (i : ι) (j : Fin (t + 1)) => a i ^ (j : ℕ)) := by
    funext i j
    by_cases hj : (j : ℕ) = 0
    · have : j = 0 := Fin.ext hj
      subst this
      simp [monicRow, e, LinearMap.funLeft]
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 (Nat.pos_of_ne_zero hj))
      simp [monicRow, e, LinearMap.funLeft]
  rw [key]
  exact hV.map' (LinearMap.funLeft k k e) (LinearMap.ker_eq_bot.2
    (LinearMap.funLeft_injective_of_surjective k k e e.surjective))

/-- Any `≤ t` of the vectors `monicRow t (a i)` (`a` injective) together with `e₀` (the form `x₀`)
are independent. -/
theorem linearIndependent_monicRow_option {ι : Type*} [Fintype ι] (a : ι → k)
    (ha : Function.Injective a) (t : ℕ) (hcard : Fintype.card ι ≤ t) :
    LinearIndependent k (fun o : Option ι =>
      Option.casesOn' o (Pi.single 0 1 : Fin (t + 1) → k) (fun i => monicRow t (a i))) := by
  classical
  rw [linearIndependent_option']
  refine ⟨linearIndependent_monicRow a ha t (by omega), ?_⟩
  intro hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hmem
  have h0 : c = 0 := by
    refine funext (Fintype.linearIndependent_iff.1
      (linearIndependent_vandermonde_rows' a ha t hcard) c ?_)
    funext j
    have := congrFun hc j.succ
    simpa [monicRow, Finset.sum_apply, Pi.single_apply] using this
  subst h0
  have := congrFun hc 0
  simp [Pi.single_apply] at this

end LocalModel
end ChowlaDraft
