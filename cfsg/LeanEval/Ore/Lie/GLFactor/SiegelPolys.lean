module

public import LeanEval.Ore.Lie.GLFactor.SiegelRegCyc

public section

namespace CFSG.LeanEval.Ore.GLCore

open Polynomial

variable {K : Type} [Field K]

lemma reverse_eq_of_coeffs (f g : K[X]) (d : ℕ) (hf : f.natDegree = d) (hg : g.natDegree ≤ d)
    (h : ∀ i ≤ d, g.coeff i = f.coeff (d - i)) : f.reverse = g := by
  ext m
  by_cases hm : m ≤ d
  · rw [coeff_reverse, hf, revAt_le hm, h m hm]
  · push Not at hm
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hm)]
    rw [coeff_reverse, hf, revAt_eq_self_of_lt hm]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma cop_phi_phis (hp : ((3 : ℕ) : K) = 0) :
    IsCoprime (X^2 + X + 2 : K[X]) (2 * X^2 + X + 1 : K[X]) := by
  have hp' : ((3 : ℕ) : K[X]) = 0 := by rw [← C_eq_natCast, hp, C_0]
  refine ⟨2 * X + 1, 2 * X + 2, ?_⟩
  push_cast at hp'
  linear_combination (2 * X^3 + 3 * X^2 + 3 * X + 1) * hp'

lemma cop_phi_psis (hp : ((3 : ℕ) : K) = 0) :
    IsCoprime (X^2 + X + 2 : K[X]) (X^3 + 2 * X^2 + 1 : K[X]) := by
  have hp' : ((3 : ℕ) : K[X]) = 0 := by rw [← C_eq_natCast, hp, C_0]
  refine ⟨X + 1, 2, ?_⟩
  push_cast at hp'
  linear_combination (X^3 + 2 * X^2 + X + 1) * hp'

lemma cop_psi_phis (hp : ((3 : ℕ) : K) = 0) :
    IsCoprime (X^3 + 2 * X + 1 : K[X]) (2 * X^2 + X + 1 : K[X]) := by
  have hp' : ((3 : ℕ) : K[X]) = 0 := by rw [← C_eq_natCast, hp, C_0]
  refine ⟨X, X^2 + X + 1, ?_⟩
  push_cast at hp'
  linear_combination (X^4 + X^3 + 2 * X^2 + X) * hp'

lemma cop_psi_psis (hp : ((3 : ℕ) : K) = 0) :
    IsCoprime (X^3 + 2 * X + 1 : K[X]) (X^3 + 2 * X^2 + 1 : K[X]) := by
  have hp' : ((3 : ℕ) : K[X]) = 0 := by rw [← C_eq_natCast, hp, C_0]
  refine ⟨2 * X, X + 1, ?_⟩
  push_cast at hp'
  linear_combination (X^4 + X^3 + 2 * X^2 + X) * hp'

lemma cop_p3_p3s (hp : ((2 : ℕ) : K) = 0) :
    IsCoprime (X^3 + X + 1 : K[X]) (X^3 + X^2 + 1 : K[X]) := by
  have hp' : ((2 : ℕ) : K[X]) = 0 := by rw [← C_eq_natCast, hp, C_0]
  refine ⟨X, X + 1, ?_⟩
  push_cast at hp'
  linear_combination (X^4 + X^3 + X^2 + X) * hp'

lemma cop_p3_p4s (hp : ((2 : ℕ) : K) = 0) :
    IsCoprime (X^3 + X + 1 : K[X]) (X^4 + X^3 + 1 : K[X]) := by
  have hp' : ((2 : ℕ) : K[X]) = 0 := by rw [← C_eq_natCast, hp, C_0]
  refine ⟨X^3 + X, X^2 + X + 1, ?_⟩
  push_cast at hp'
  linear_combination (X^6 + X^5 + 2 * X^4 + X^3 + X^2 + X) * hp'

lemma cop_p4_p3s (hp : ((2 : ℕ) : K) = 0) :
    IsCoprime (X^4 + X + 1 : K[X]) (X^3 + X^2 + 1 : K[X]) := by
  have hp' : ((2 : ℕ) : K[X]) = 0 := by rw [← C_eq_natCast, hp, C_0]
  refine ⟨X + 1, X^2, ?_⟩
  push_cast at hp'
  linear_combination (X^5 + X^4 + X^2 + X) * hp'

lemma cop_p4_p4s (hp : ((2 : ℕ) : K) = 0) :
    IsCoprime (X^4 + X + 1 : K[X]) (X^4 + X^3 + 1 : K[X]) := by
  have hp' : ((2 : ℕ) : K[X]) = 0 := by rw [← C_eq_natCast, hp, C_0]
  refine ⟨X^3 + X + 1, X^3 + X^2, ?_⟩
  push_cast at hp'
  linear_combination (X^7 + X^6 + X^5 + X^4 + X^3 + X^2 + X) * hp'

lemma rev_phi : (X ^ 2 + X + 2 : K[X]).reverse = 2 * X ^ 2 + X + 1 := by
  refine reverse_eq_of_coeffs _ _ 2 ?_ ?_ ?_
  · compute_degree!
  · compute_degree
  · intro i hi
    interval_cases i <;> simp [coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]

lemma rev_psi : (X ^ 3 + 2 * X + 1 : K[X]).reverse = X ^ 3 + 2 * X ^ 2 + 1 := by
  refine reverse_eq_of_coeffs _ _ 3 ?_ ?_ ?_
  · compute_degree!
  · compute_degree
  · intro i hi
    interval_cases i <;> simp [coeff_X_pow, coeff_X, coeff_one, coeff_ofNat_mul]

lemma rev_p3 : (X ^ 3 + X + 1 : K[X]).reverse = X ^ 3 + X ^ 2 + 1 := by
  refine reverse_eq_of_coeffs _ _ 3 ?_ ?_ ?_
  · compute_degree!
  · compute_degree
  · intro i hi
    interval_cases i <;> simp [coeff_X_pow, coeff_X, coeff_one]

lemma rev_p4 : (X ^ 4 + X + 1 : K[X]).reverse = X ^ 4 + X ^ 3 + 1 := by
  refine reverse_eq_of_coeffs _ _ 4 ?_ ?_ ?_
  · compute_degree!
  · compute_degree
  · intro i hi
    interval_cases i <;> simp [coeff_X_pow, coeff_X, coeff_one]

lemma reverse_pow' (f : K[X]) (k : ℕ) : (f ^ k).reverse = f.reverse ^ k := by
  induction k with
  | zero => simpa using reverse_C (1 : K)
  | succ k ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

lemma coprime_two (u v : K[X]) (h1 : IsCoprime u u.reverse) (h2 : IsCoprime u v.reverse)
    (h3 : IsCoprime v u.reverse) (h4 : IsCoprime v v.reverse) (a b : ℕ) :
    IsCoprime (u ^ a * v ^ b) (u ^ a * v ^ b).reverse := by
  rw [reverse_mul_of_domain, reverse_pow', reverse_pow']
  refine IsCoprime.mul_left (IsCoprime.mul_right ?_ ?_) (IsCoprime.mul_right ?_ ?_)
  · exact h1.pow
  · exact h2.pow
  · exact h3.pow
  · exact h4.pow

lemma not_irreducible_of_mul {f x y : K[X]} (hf : f = x * y) (hx : 1 ≤ x.natDegree)
    (hy : 1 ≤ y.natDegree) : ¬ Irreducible f := by
  intro h
  rcases h.isUnit_or_isUnit hf with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · have := natDegree_eq_zero_of_isUnit hu; omega

lemma natDegree_two (u v : K[X]) (hu : u.Monic) (hv : v.Monic) (a b : ℕ) :
    (u ^ a * v ^ b).natDegree = a * u.natDegree + b * v.natDegree := by
  rw [(hu.pow a).natDegree_mul (hv.pow b), hu.natDegree_pow, hv.natDegree_pow]

lemma not_irreducible_two (u v : K[X]) (hu : u.Monic) (hv : v.Monic) (hu1 : 1 ≤ u.natDegree)
    (hv1 : 1 ≤ v.natDegree) (a b : ℕ) (hab : 2 ≤ a + b) : ¬ Irreducible (u ^ a * v ^ b) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : 2 ≤ b := by omega
    refine not_irreducible_of_mul (x := v) (y := u ^ 0 * v ^ (b - 1)) ?_ hv1 ?_
    · simp only [pow_zero, one_mul]
      conv_lhs => rw [show b = 1 + (b - 1) by omega, pow_add, pow_one]
    · rw [natDegree_two u v hu hv]
      have := Nat.mul_le_mul (show 1 ≤ b - 1 by omega) hv1
      omega
  · refine not_irreducible_of_mul (x := u) (y := u ^ (a - 1) * v ^ b) ?_ hu1 ?_
    · conv_lhs => rw [show a = 1 + (a - 1) by omega, pow_add, pow_one]
      rw [mul_assoc]
    · rw [natDegree_two u v hu hv]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · have := Nat.mul_le_mul (show 1 ≤ a - 1 by omega) hu1
        omega
      · have := Nat.mul_le_mul hb hv1
        omega

lemma char_facts (p : ℕ) (hp : p.Prime) [Finite K] (hk : Nat.card K = p) : ((p : ℕ) : K) = 0 := by
  have := card_nsmul_eq_zero' (G := K) (x := 1)
  rw [hk] at this
  simpa using this

/-- the data of the polynomial needed -/
@[expose] def GoodPoly (n : ℕ) (f : K[X]) : Prop :=
  f.Monic ∧ f.natDegree = n ∧ f.coeff 0 ≠ 0 ∧ ¬ Irreducible f ∧ IsCoprime f f.reverse

lemma exists_poly_q3 [Finite K] (hk : Nat.card K = 3) (n : ℕ) (hn : 4 ≤ n) :
    ∃ f : K[X], GoodPoly n f := by
  have h3 : ((3 : ℕ) : K) = 0 := char_facts 3 Nat.prime_three hk
  have h2 : (2 : K) ≠ 0 := fun h => by
    have : (1 : K) = 0 := by
      have e : (1 : K) = ((3 : ℕ) : K) - 2 := by push_cast; ring
      rw [e, h3, h]; simp
    exact one_ne_zero this
  have hphi : (X ^ 2 + X + 2 : K[X]).Monic := by monicity!
  have hpsi : (X ^ 3 + 2 * X + 1 : K[X]).Monic := by monicity!
  have dphi : (X ^ 2 + X + 2 : K[X]).natDegree = 2 := by compute_degree!
  have dpsi : (X ^ 3 + 2 * X + 1 : K[X]).natDegree = 3 := by compute_degree!
  obtain ⟨a, b, hb, hab, hn2⟩ : ∃ a b : ℕ, b ≤ 1 ∧ 2 * a + 3 * b = n ∧ 2 ≤ a + b := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, 0, by omega, by omega, by omega⟩
    · exact ⟨m - 1, 1, by omega, by omega, by omega⟩
  refine ⟨(X ^ 2 + X + 2 : K[X]) ^ a * (X ^ 3 + 2 * X + 1 : K[X]) ^ b, (hphi.pow a).mul (hpsi.pow b),
    ?_, ?_, ?_, ?_⟩
  · rw [natDegree_two _ _ hphi hpsi, dphi, dpsi]; omega
  · simp only [coeff_zero_eq_eval_zero, eval_mul, eval_pow]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
    simp [h2]
  · exact not_irreducible_two _ _ hphi hpsi (by omega) (by omega) a b hn2
  · refine coprime_two _ _ ?_ ?_ ?_ ?_ a b
    · rw [rev_phi]; exact cop_phi_phis h3
    · rw [rev_psi]; exact cop_phi_psis h3
    · rw [rev_phi]; exact cop_psi_phis h3
    · rw [rev_psi]; exact cop_psi_psis h3

lemma exists_poly_q2 [Finite K] (hk : Nat.card K = 2) (n : ℕ) (hn : 6 ≤ n) :
    ∃ f : K[X], GoodPoly n f := by
  have h2 : ((2 : ℕ) : K) = 0 := char_facts 2 Nat.prime_two hk
  have hp3 : (X ^ 3 + X + 1 : K[X]).Monic := by monicity!
  have hp4 : (X ^ 4 + X + 1 : K[X]).Monic := by monicity!
  have d3 : (X ^ 3 + X + 1 : K[X]).natDegree = 3 := by compute_degree!
  have d4 : (X ^ 4 + X + 1 : K[X]).natDegree = 4 := by compute_degree!
  obtain ⟨a, b, hab, hn2⟩ : ∃ a b : ℕ, 3 * a + 4 * b = n ∧ 2 ≤ a + b := by
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h
    · exact ⟨n / 3, 0, by omega, by omega⟩
    · exact ⟨(n - 4) / 3, 1, by omega, by omega⟩
    · exact ⟨(n - 8) / 3, 2, by omega, by omega⟩
  refine ⟨(X ^ 3 + X + 1 : K[X]) ^ a * (X ^ 4 + X + 1 : K[X]) ^ b, (hp3.pow a).mul (hp4.pow b),
    ?_, ?_, ?_, ?_⟩
  · rw [natDegree_two _ _ hp3 hp4, d3, d4]; omega
  · simp only [coeff_zero_eq_eval_zero, eval_mul, eval_pow]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one]
    simp
  · exact not_irreducible_two _ _ hp3 hp4 (by omega) (by omega) a b hn2
  · refine coprime_two _ _ ?_ ?_ ?_ ?_ a b
    · rw [rev_p3]; exact cop_p3_p3s h2
    · rw [rev_p4]; exact cop_p3_p4s h2
    · rw [rev_p3]; exact cop_p4_p3s h2
    · rw [rev_p4]; exact cop_p4_p4s h2

lemma exists_lam [Finite K] (h4 : 4 ≤ Nat.card K) : ∃ l : K, l ≠ 0 ∧ l * l ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hsub : (Set.univ : Set K) ⊆ {0, 1, -1} := by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · have := hcon x hx
      have : (x - 1) * (x + 1) = 0 := by linear_combination this
      rcases mul_eq_zero.1 this with h | h
      · simp [sub_eq_zero.1 h]
      · simp [eq_neg_of_add_eq_zero_left h]
  have h1 : Set.ncard (Set.univ : Set K) ≤ Set.ncard ({0, 1, -1} : Set K) :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : Set.ncard ({0, 1, -1} : Set K) ≤ 3 := by
    refine (Set.ncard_insert_le _ _).trans ?_
    have := Set.ncard_insert_le (1 : K) {-1}
    rw [Set.ncard_singleton] at this
    omega
  rw [Set.ncard_univ] at h1
  omega

lemma rev_lin (l : K) : (X - C l : K[X]).reverse = 1 - C l * X := by
  refine reverse_eq_of_coeffs _ _ 1 ?_ ?_ ?_
  · exact natDegree_X_sub_C l
  · compute_degree
  · intro i hi
    interval_cases i <;> simp [coeff_X, coeff_C, coeff_one]

lemma cop_lin (l : K) (hl : l * l ≠ 1) : IsCoprime (X - C l : K[X]) (1 - C l * X) := by
  have hu : (1 - l * l) ≠ 0 := fun h => hl (by linear_combination -h)
  refine ⟨C (l / (1 - l * l)), C (1 / (1 - l * l)), ?_⟩
  have e : (C (l / (1 - l * l)) * (X - C l) + C (1 / (1 - l * l)) * (1 - C l * X) : K[X]) =
      C (1 / (1 - l * l)) * (C l * (X - C l) + (1 - C l * X)) := by
    rw [div_eq_mul_one_div l, C_mul]; ring
  rw [e]
  have : (C l * (X - C l) + (1 - C l * X) : K[X]) = C (1 - l * l) := by
    simp only [C_sub, C_mul, C_1]; ring
  rw [this, ← C_mul]
  have : 1 / (1 - l * l) * (1 - l * l) = 1 := one_div_mul_cancel hu
  rw [this, C_1]

lemma exists_poly_big [Finite K] (h4 : 4 ≤ Nat.card K) (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : K[X], GoodPoly n f := by
  obtain ⟨l, hl0, hl⟩ := exists_lam h4
  have hm : (X - C l : K[X]).Monic := monic_X_sub_C l
  refine ⟨(X - C l : K[X]) ^ n, hm.pow n, ?_, ?_, ?_, ?_⟩
  · rw [hm.natDegree_pow, natDegree_X_sub_C]; simp
  · simp [coeff_zero_eq_eval_zero, hl0]
  · refine not_irreducible_of_mul (x := X - C l) (y := (X - C l) ^ (n - 1)) ?_ ?_ ?_
    · conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    · rw [natDegree_X_sub_C]
    · rw [hm.natDegree_pow, natDegree_X_sub_C]; omega
  · rw [reverse_pow', rev_lin]
    exact (cop_lin l hl).pow

end CFSG.LeanEval.Ore.GLCore
