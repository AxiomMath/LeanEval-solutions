module

public import Mathlib.Tactic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorization.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-E S-D: Step D of the Euler-characteristic route (pure combinatorics)

(notes/CS-E3.md §2.5.)  If `e : G → ℂ` on a finite additive commutative group satisfies
`e 0 = 2`, is invariant under multiplication by units prime to the order (Galois), and satisfies
the cover relation `Σ_{k<D} e(k a) = q^β Σ_{k<c} e(k q^β a)` for every `a` of order `D = q^β c > 1`,
then `e ≡ 2`.  Proof: strong induction on the order.
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

open Finset

/-- **Step D.** See the module docstring. -/
theorem euler_eq_two_of_galois_cover {G : Type*} [AddCommGroup G] [Finite G]
    (e : G → ℂ) (base : e 0 = 2)
    (galois : ∀ (a : G) (u : ℕ), Nat.Coprime u (addOrderOf a) → e (u • a) = e a)
    (cover : ∀ (a : G), 1 < addOrderOf a → ∀ q : ℕ, q.Prime → q ∣ addOrderOf a →
      ∀ β c : ℕ, addOrderOf a = q ^ β * c → ¬ q ∣ c →
      ∑ k ∈ range (addOrderOf a), e (k • a) =
        (q ^ β : ℂ) * ∑ k ∈ range c, e (k • (q ^ β • a))) :
    ∀ a, e a = 2 := by
  suffices h : ∀ n, ∀ a : G, addOrderOf a = n → e a = 2 by exact fun a => h _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn
  have hpos : 0 < addOrderOf a := addOrderOf_pos a
  by_cases hD : addOrderOf a = 1
  · rw [AddMonoid.addOrderOf_eq_one_iff.mp hD]; exact base
  have hD1 : 1 < addOrderOf a := by omega
  set D := addOrderOf a with hDdef
  obtain ⟨q, hq, hqD⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
  set β := D.factorization q with hβ
  set c := D / q ^ β with hc
  have hdvd : q ^ β ∣ D := Nat.ordProj_dvd D q
  have hDc : D = q ^ β * c := (Nat.mul_div_cancel' hdvd).symm
  have hqc : ¬ q ∣ c := Nat.not_dvd_ordCompl hq (by omega)
  have hβpos : 0 < β := hq.factorization_pos_of_dvd (by omega) hqD
  have hqβ : 1 < q ^ β := Nat.one_lt_pow hβpos.ne' hq.one_lt
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h] at hDc; omega
    · exact h
  have hcD : c < D := by rw [hDc]; exact lt_mul_of_one_lt_left hcpos hqβ
  have key := cover a hD1 q hq hqD β c hDc hqc
  -- RHS
  have hR : ∑ k ∈ range c, e (k • (q ^ β • a)) = 2 * c := by
    have : ∀ k ∈ range c, e (k • (q ^ β • a)) = 2 := by
      intro k _
      refine ih _ (lt_of_le_of_lt ?_ (hn ▸ hcD)) _ rfl
      apply Nat.le_of_dvd hcpos
      have h : c • q ^ β • a = 0 := by
        rw [smul_smul, mul_comm, ← hDc]
        exact addOrderOf_nsmul_eq_zero a
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_comm, h, smul_zero]
    rw [Finset.sum_congr rfl this]; simp [mul_comm]
  -- LHS
  have hsplit := Finset.sum_filter_add_sum_filter_not (range D) (fun k => Nat.Coprime D k)
    (fun k => e (k • a))
  have hU : ∑ k ∈ (range D).filter (fun k => Nat.Coprime D k), e (k • a) =
      (Nat.totient D : ℂ) * e a := by
    rw [Finset.sum_congr rfl (g := fun _ => e a)]
    · simp [Nat.totient]
    · intro k hk
      exact galois a k (Nat.Coprime.symm (Finset.mem_filter.mp hk).2)
  have hN : ∑ k ∈ (range D).filter (fun k => ¬ Nat.Coprime D k), e (k • a) =
      2 * ((D : ℂ) - Nat.totient D) := by
    rw [Finset.sum_congr rfl (g := fun _ => (2 : ℂ))]
    · have h1 := Finset.card_filter_add_card_filter_not (s := range D) (fun k => Nat.Coprime D k)
      have h2 : ((range D).filter (fun k => ¬ Nat.Coprime D k)).card = D - Nat.totient D := by
        have : Nat.totient D ≤ D := Nat.totient_le D
        simp only [Nat.totient, card_range] at h1 ⊢
        omega
      have h3 : Nat.totient D ≤ D := Nat.totient_le D
      simp only [sum_const, h2, nsmul_eq_mul]
      push_cast [h3]
      ring
    · intro k hk
      have hg : Nat.gcd D k ≠ 1 := (Finset.mem_filter.mp hk).2
      have hg0 : 0 < Nat.gcd D k := Nat.gcd_pos_of_pos_left _ hpos
      refine ih _ ?_ _ rfl
      calc addOrderOf (k • a) ≤ D / Nat.gcd D k := by
            apply Nat.le_of_dvd (Nat.div_pos (Nat.gcd_le_left _ hpos) hg0)
            rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_smul]
            obtain ⟨D', hD'⟩ := Nat.gcd_dvd_left D k
            obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right D k
            generalize Nat.gcd D k = g at hD' hk' hg0
            have e1 : D / g = D' := by
              rw [hD', Nat.mul_div_cancel_left _ hg0]
            have e2 : D / g * k = D * k' := by
              rw [e1, hk', hD']; ring
            rw [e2, mul_comm, ← smul_smul]
            have : D • a = 0 := addOrderOf_nsmul_eq_zero a
            rw [this, smul_zero]
        _ < n := by
            rw [← hn]
            exact Nat.div_lt_self hpos (by omega)
  have hφ : 0 < Nat.totient D := Nat.totient_pos.mpr hpos
  have : (Nat.totient D : ℂ) * e a = Nat.totient D * 2 := by
    have hh : ((D : ℂ)) = q ^ β * c := by exact_mod_cast hDc
    rw [hR] at key
    rw [← hsplit, hU, hN] at key
    linear_combination key - 2 * hh
  exact mul_left_cancel₀ (by exact_mod_cast hφ.ne') this

end DirichletWeylBound.CharSum
