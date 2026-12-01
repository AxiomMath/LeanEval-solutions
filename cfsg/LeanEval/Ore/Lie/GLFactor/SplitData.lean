module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Admissible eigenvalue data for `q ≥ 2n+3`
-/

public section

namespace CFSG.LeanEval.Ore

variable {n : ℕ} {K : Type} [Field K] [Finite K]

theorem exists_split_data (hn : 0 < n) (hq : 2 * n + 3 ≤ Nat.card K) :
    ∃ d : Fin n → K, (∀ i, d i ≠ 0) ∧ Function.Injective d ∧ (∀ i, d i ≠ 1) ∧
      (∀ i j, i ≠ j → d i * d j ≠ 1) ∧ IsSquare (∏ i, d i) := by
  classical
  haveI := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hN : orderOf g = Nat.card K - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  set N := Nat.card K - 1 with hNdef
  have hNn : 2 * n + 2 ≤ N := by omega
  set last : Fin n := ⟨n - 1, by omega⟩ with hlast
  set δ : ℕ := (∑ i : Fin n, ((i : ℕ) + 1)) % 2 with hδ
  set a : Fin n → ℕ := fun i => (i : ℕ) + 1 + (if i = last then δ else 0) with ha
  have hδ1 : δ ≤ 1 := by omega
  have ha1 : ∀ i, 1 ≤ a i := fun i => by simp only [ha]; omega
  have ha2 : ∀ i, a i ≤ n + 1 := fun i => by
    simp only [ha]; have := i.isLt; split_ifs <;> omega
  have hinj : Function.Injective a := by
    intro i j hij
    simp only [ha] at hij
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    by_cases h1 : i = last <;> by_cases h2 : j = last
    · rw [h1, h2]
    · rw [if_pos h1, if_neg h2] at hij
      have : (i : ℕ) = n - 1 := by rw [h1]
      omega
    · rw [if_neg h1, if_pos h2] at hij
      have : (j : ℕ) = n - 1 := by rw [h2]
      omega
    · rw [if_neg h1, if_neg h2] at hij; omega
  have hsum : (∑ i, a i) % 2 = 0 := by
    have e : ∑ i, a i = ∑ i : Fin n, ((i : ℕ) + 1) + ∑ i : Fin n, (if i = last then δ else 0) :=
      Finset.sum_add_distrib
    rw [e, Finset.sum_ite_eq' Finset.univ last (fun _ => δ)]
    simp only [Finset.mem_univ, if_true]
    omega
  refine ⟨fun i => ((g ^ a i : Kˣ) : K), fun i => Units.ne_zero _, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have := Units.ext hij
    have := pow_injOn_Iio_orderOf (x := g) (by simp [hN]; have := ha2 i; omega)
      (by simp [hN]; have := ha2 j; omega) this
    exact hinj this
  · intro i h
    have h1 : g ^ a i = 1 := Units.ext (by simpa using h)
    have := orderOf_dvd_of_pow_eq_one h1
    rw [hN] at this
    have := Nat.le_of_dvd (by have := ha1 i; omega) this
    have := ha2 i
    omega
  · intro i j hij h
    have h1 : g ^ (a i + a j) = 1 := Units.ext (by simpa [pow_add] using h)
    have := orderOf_dvd_of_pow_eq_one h1
    rw [hN] at this
    have h2 := Nat.le_of_dvd (by have := ha1 i; have := ha1 j; omega) this
    have := ha2 i
    have := ha2 j
    have hne : a i ≠ a j := fun h => hij (hinj h)
    have : a i + a j ≤ 2 * n + 1 := by omega
    omega
  · have e : ∏ i, ((g ^ a i : Kˣ) : K) = ((g ^ (∑ i, a i) : Kˣ) : K) := by
      rw [← Finset.prod_pow_eq_pow_sum, Units.coe_prod]
    rw [e]
    obtain ⟨m, hm⟩ : ∃ m, ∑ i, a i = m + m := ⟨(∑ i, a i) / 2, by omega⟩
    rw [hm, pow_add, Units.val_mul]
    exact ⟨((g ^ m : Kˣ) : K), rfl⟩

end CFSG.LeanEval.Ore
