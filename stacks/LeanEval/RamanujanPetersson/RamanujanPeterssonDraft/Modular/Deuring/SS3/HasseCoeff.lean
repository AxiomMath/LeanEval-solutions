module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# The Hasse coefficient over `F_{pⁿ}` (node C-SS3)

For `g` of degree `< 2p - 1` over a field of characteristic `p`, the coefficient of `x^{pⁿ-1}` in
`g^{1 + p + … + p^{n-1}}` is `(coeff_{p-1} g)^{1 + p + … + p^{n-1}}`: no carries are possible.
Applied to `g = f^{(p-1)/2}`, `f` a cubic, `g^{(pⁿ-1)/(p-1)} = f^{(pⁿ-1)/2}`.
-/

@[expose] public section

namespace RamanujanPetersson.SS3

open Polynomial Finset

theorem coeff_pow_geom {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (g : F[X]) (hg : g.natDegree < 2 * p - 1) (n : ℕ) :
    (g ^ (∑ k ∈ range n, p ^ k)).coeff (p ^ n - 1) =
      (g.coeff (p - 1)) ^ (∑ k ∈ range n, p ^ k) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  induction n with
  | zero => simp
  | succ n ih =>
    set S := ∑ k ∈ range n, p ^ k with hS
    have hS' : ∑ k ∈ range (n + 1), p ^ k = 1 + p * S := by
      rw [Finset.sum_range_succ', hS, Finset.mul_sum]
      simp [pow_succ, mul_comm, add_comm]
    rw [hS']
    set h := g ^ S with hh
    have hpow : g ^ (1 + p * S) = g * h ^ p := by
      rw [pow_add, pow_one, pow_mul', hh]
    rw [hpow]
    have hexp : h ^ p = (expand F p h).map (frobenius F p) := (map_frobenius_expand p h).symm
    have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
    have hN : p ^ (n + 1) - 1 = (p - 1) + p * (p ^ n - 1) := by
      rw [pow_succ]
      zify [hpn, show 1 ≤ p by omega, show 1 ≤ p ^ n * p from by nlinarith]
      ring
    rw [coeff_mul, Finset.sum_eq_single (p - 1, p * (p ^ n - 1))]
    · simp only
      rw [hexp, coeff_map, coeff_expand (by omega), if_pos (Dvd.intro _ rfl),
        Nat.mul_div_cancel_left _ (by omega), ih]
      simp only [frobenius_def]
      rw [pow_add, pow_one, ← pow_mul, mul_comm S p, pow_mul]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      simp only at hij hne
      by_cases hi : g.natDegree < i
      · simp [coeff_eq_zero_of_natDegree_lt hi]
      · by_cases hj : p ∣ j
        · exfalso
          obtain ⟨c, rfl⟩ := hj
          apply hne
          have h1 : i + p * c = (p - 1) + p * (p ^ n - 1) := by rw [← hN]; exact hij
          have hilt : i < 2 * p - 1 := lt_of_le_of_lt (not_lt.1 hi) hg
          have hcM : c = p ^ n - 1 := by
            by_contra hc
            rcases lt_or_gt_of_ne hc with hlt | hgt
            · have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hlt)
              rw [Nat.mul_succ] at this
              omega
            · have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hgt)
              rw [Nat.mul_succ] at this
              omega
          rw [hcM] at h1
          have hi' : i = p - 1 := by omega
          rw [hi', hcM]
        · have : (expand F p h).coeff j = 0 := by
            rw [coeff_expand (by omega), if_neg hj]
          rw [hexp, coeff_map, this]
          simp
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      exact hN.symm

theorem mul_geom_sum_nat (p : ℕ) (hp : 2 ≤ p) (n : ℕ) :
    (p - 1) * ∑ i ∈ range n, p ^ i = p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [Finset.sum_range_succ, mul_add, ihn, pow_succ]
    have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
    zify [h1, show 1 ≤ p by omega, show 1 ≤ p ^ n * p from by nlinarith]
    ring

/-- `A_q(f) = 0 ⇒ A_p(f) = 0` for the cubic `f = x³ + ax + b` over `F_{pⁿ}`. -/
theorem coeff_p_sub_one_eq_zero {F : Type*} [Field F] [Fintype F] (p n : ℕ) [hp : Fact p.Prime]
    [CharP F p] (hcard : Fintype.card F = p ^ n) (hn : 1 ≤ n) (hp2 : p ≠ 2) (a b : F)
    (h : ((X ^ 3 + C a * X + C b) ^ ((Fintype.card F - 1) / 2)).coeff (Fintype.card F - 1) = 0) :
    ((X ^ 3 + C a * X + C b) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  have hpo : Odd p := hp.out.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hpo
  set f : F[X] := X ^ 3 + C a * X + C b with hf
  set m := (p - 1) / 2 with hm
  have hmk : m = k := by omega
  have hdeg : (f ^ m).natDegree < 2 * p - 1 := by
    refine lt_of_le_of_lt natDegree_pow_le ?_
    have h3 : f.natDegree ≤ 3 := by rw [hf]; compute_degree
    have := Nat.mul_le_mul_left m h3
    omega
  have hp2' : 2 ≤ p := hp.out.two_le
  have hgeom : (p - 1) * ∑ i ∈ range n, p ^ i = p ^ n - 1 := mul_geom_sum_nat p hp2' n
  have hexp : (Fintype.card F - 1) / 2 = m * ∑ i ∈ range n, p ^ i := by
    have h2m : (p - 1) = 2 * m := by omega
    have e : (p - 1) * ∑ i ∈ range n, p ^ i = 2 * (m * ∑ i ∈ range n, p ^ i) := by
      rw [h2m]; ring
    rw [hcard, ← hgeom, e]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hexp, hcard, pow_mul, coeff_pow_geom p (f ^ m) hdeg n] at h
  have hS : ∑ i ∈ range n, p ^ i ≠ 0 := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp
  exact (pow_eq_zero_iff hS).1 h

/-- `A_q(f) = A_p(f)^{1 + p + … + p^{n-1}}` for the cubic `f = x³ + ax + b` over `F_{pⁿ}`. -/
theorem coeff_q_eq_pow {F : Type*} [Field F] [Fintype F] (p n : ℕ) [hp : Fact p.Prime]
    [CharP F p] (hcard : Fintype.card F = p ^ n) (hp2 : p ≠ 2) (a b : F) :
    ((X ^ 3 + C a * X + C b) ^ ((Fintype.card F - 1) / 2)).coeff (Fintype.card F - 1) =
      (((X ^ 3 + C a * X + C b) ^ ((p - 1) / 2)).coeff (p - 1)) ^ ∑ i ∈ range n, p ^ i := by
  have hpo : Odd p := hp.out.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hpo
  set f : F[X] := X ^ 3 + C a * X + C b with hf
  set m := (p - 1) / 2 with hm
  have hmk : m = k := by omega
  have hdeg : (f ^ m).natDegree < 2 * p - 1 := by
    refine lt_of_le_of_lt natDegree_pow_le ?_
    have h3 : f.natDegree ≤ 3 := by rw [hf]; compute_degree
    have := Nat.mul_le_mul_left m h3
    omega
  have hp2' : 2 ≤ p := hp.out.two_le
  have hgeom : (p - 1) * ∑ i ∈ range n, p ^ i = p ^ n - 1 := mul_geom_sum_nat p hp2' n
  have hexp : (Fintype.card F - 1) / 2 = m * ∑ i ∈ range n, p ^ i := by
    have h2m : (p - 1) = 2 * m := by omega
    have e : (p - 1) * ∑ i ∈ range n, p ^ i = 2 * (m * ∑ i ∈ range n, p ^ i) := by
      rw [h2m]; ring
    rw [hcard, ← hgeom, e]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [hexp, hcard, pow_mul, coeff_pow_geom p (f ^ m) hdeg n]

end RamanujanPetersson.SS3
