module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# D1 node ARI: an integer that is a square modulo every prime `p ≡ 1 (mod 3)` is, up to squares,
`1` or `-3` (Dirichlet + quadratic reciprocity). Used to identify the trace field of `Δ` with
`ℚ(√-3)` (BMRS Thm 4.8(ii) for quadratic fields).

Proof: write `d = m² s` with `s` squarefree. If `s` has an odd prime factor `q ≠ 3`, Dirichlet + CRT
gives a prime `p ≡ 1 mod 24|s/q|` that is a nonresidue mod `q`, so `(s/p) = (p/q) = -1`. Otherwise
`s ∈ {-1, 2, -2, 3, 6, -6}` and a prime `p ≡ 7` or `13 (mod 24)` works.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

/-- Dirichlet in the form we use: a prime `> n` in a given class mod `N`, as a natural remainder. -/
theorem exists_prime_gt_mod (n N A : ℕ) (hN : N ≠ 0) (hA : A.Coprime N) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p % N = A % N := by
  obtain ⟨p, hp, hpp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq n (q := N) (a := (A : ℤ)) hN
      (by exact_mod_cast (Nat.isCoprime_iff_coprime.mpr hA))
  refine ⟨p, hpp, hp, ?_⟩
  have := (Int.natCast_modEq_iff (a := p) (b := A) (n := N)).mp (by exact_mod_cast hmod)
  exact this

/-- For a prime `p ≡ 7 (mod 24)`: `(-1/p) = -1`, `(3/p) = -1` and `(2/p) = 1`. -/
theorem jacobi_neg_one_class_7 (p : ℕ) (hp : p.Prime) (h : p % 24 = 7) :
    jacobiSym (-1) p = -1 ∧ jacobiSym 3 p = -1 ∧ jacobiSym 2 p = 1 := by
  have hodd : Odd p := by rw [Nat.odd_iff]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_eq_if_mod_four]
    have : p % 4 = 3 := by omega
    simp [this]; omega
  · have h1 := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (b := p) (by norm_num)
      (by omega)
    have h2 : jacobiSym (p : ℤ) 3 = 1 := by
      rw [jacobiSym.mod_left' (a₂ := 1)]
      · simp
      · push_cast; omega
    simpa [h2] using h1
  · rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have : p % 8 = 7 := by omega
    have h2 : p % 2 ≠ 0 := by omega
    simp [this, h2]

/-- For a prime `p ≡ 13 (mod 24)`: `(2/p) = -1`, `(-2/p) = -1` and `(3/p) = 1`. -/
theorem jacobi_class_13 (p : ℕ) (hp : p.Prime) (h : p % 24 = 13) :
    jacobiSym 2 p = -1 ∧ jacobiSym (-2) p = -1 ∧ jacobiSym 3 p = 1 := by
  have hodd : Odd p := by rw [Nat.odd_iff]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have : p % 8 = 5 := by omega
    have h2 : p % 2 ≠ 0 := by omega
    simp [this, h2]
  · rw [jacobiSym.at_neg_two hodd, ZMod.χ₈'_nat_eq_if_mod_eight]
    have : p % 8 = 5 := by omega
    have h2 : p % 2 ≠ 0 := by omega
    simp [this, h2]
  · have h1 := jacobiSym.quadratic_reciprocity_one_mod_four' (a := 3) (b := p) (by decide)
      (by omega)
    have h2 : jacobiSym (p : ℤ) 3 = 1 := by
      rw [jacobiSym.mod_left' (a₂ := 1)]
      · simp
      · push_cast; omega
    simpa [h2] using h1

/-- the case where `s` has an odd prime factor different from `3`. -/
theorem exists_prime_case_A (s : ℤ) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hsq : Squarefree s) (hqs : (q : ℤ) ∣ s) (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p % 3 = 1 ∧ jacobiSym s p = -1 := by
  obtain ⟨r, rfl⟩ := hqs
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hsq
  have hqr : ¬ (q : ℤ) ∣ r := by
    intro h
    have := hsq (q : ℤ) (by obtain ⟨t, rfl⟩ := h; exact ⟨t, by ring⟩)
    exact hq.one_lt.ne' (by simpa using Int.isUnit_iff.mp this |>.resolve_right (by omega))
  set M := 24 * r.natAbs with hM
  have hM0 : M ≠ 0 := by simp [hM, hr0]
  have hMq : M.Coprime q := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr ?_)
    intro h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · have : q ∣ 2 ^ 3 * 3 := by simpa using h
      rcases (Nat.Prime.dvd_mul hq).mp this with h | h
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
    · exact hqr (Int.natCast_dvd.mpr h)
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; exact hq2)
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have hMq0 : M * q ≠ 0 := Nat.mul_ne_zero hM0 hq.ne_zero
  haveI : NeZero (M * q) := ⟨hMq0⟩
  haveI : NeZero M := ⟨hM0⟩
  let e := ZMod.chineseRemainder hMq
  let c : ZMod (M * q) := e.symm (1, a)
  have hcu : IsUnit c := by
    have : IsUnit ((1 : ZMod M), a) := Prod.isUnit_iff.mpr ⟨isUnit_one, Ne.isUnit ha0⟩
    exact (this.map e.symm.toRingHom.toMonoidHom : _)
  have hcop : c.val.Coprime (M * q) := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hcu
  obtain ⟨p, hpp, hnp, hpm⟩ := exists_prime_gt_mod n (M * q) c.val hMq0 hcop
  have hpc : ((p : ℕ) : ZMod (M * q)) = c := by
    rw [← ZMod.natCast_zmod_val c]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hpm
  have hpe : e (p : ZMod (M * q)) = ((p : ZMod M), (p : ZMod q)) := by
    rw [map_natCast]; exact Prod.ext (by simp) (by simp)
  rw [hpc] at hpe
  have he : e c = (1, a) := e.apply_symm_apply _
  rw [he] at hpe
  have h1 : (p : ZMod M) = 1 := (congrArg Prod.fst hpe).symm
  have h2 : (p : ZMod q) = a := (congrArg Prod.snd hpe).symm
  have hM1 : 1 < M := by
    have : 0 < r.natAbs := Int.natAbs_pos.mpr hr0
    omega
  have hpM : p % M = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' p 1 M).mp (by simpa using h1)
    rwa [Nat.mod_eq_of_lt hM1] at this
  have hp24 : p % 24 = 1 := by
    have : 24 ∣ M := Dvd.intro _ rfl
    have := (Nat.mod_mod_of_dvd p this).symm
    rw [hpM] at this; simpa using this
  have hpr : p % (4 * r.natAbs) = 1 := by
    have hd : 4 * r.natAbs ∣ M := ⟨6, by omega⟩
    have h := (Nat.mod_mod_of_dvd p hd).symm
    rw [hpM] at h
    have hlt : 1 < 4 * r.natAbs := by
      have : 0 < r.natAbs := Int.natAbs_pos.mpr hr0
      omega
    simpa [Nat.mod_eq_of_lt hlt] using h
  refine ⟨p, hpp, hnp, by omega, ?_⟩
  have hodd : Odd p := by rw [Nat.odd_iff]; omega
  have hJr : jacobiSym r p = 1 := by
    rw [jacobiSym.mod_right r hodd, hpr]; simp
  have hJq : jacobiSym (q : ℤ) p = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (hq.odd_of_ne_two hq2) (by omega)]
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
    rw [Int.cast_natCast, h2]; exact ha
  rw [jacobiSym.mul_left, hJq, hJr]; simp

/-- A squarefree integer `s ∉ {1, -3}` is a Jacobi nonresidue modulo arbitrarily large primes `p ≡ 1 (mod 3)`. -/
theorem exists_prime_nonsq (s : ℤ) (hs : Squarefree s) (h1 : s ≠ 1) (h3 : s ≠ -3) (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p % 3 = 1 ∧ jacobiSym s p = -1 := by
  by_cases hA : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ (q : ℤ) ∣ s
  · obtain ⟨q, hq, hq2, hq3, hqs⟩ := hA
    exact exists_prime_case_A s q hq hq2 hq3 hs hqs n
  push Not at hA
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hsn : Squarefree s.natAbs := Int.squarefree_natAbs.mpr hs
  have hpf : s.natAbs.primeFactors ⊆ {2, 3} := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    obtain ⟨hqp, hqd, -⟩ := hq
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hA q hqp hnot.1 hnot.2 (Int.natCast_dvd.mpr hqd)
  have hprod := Nat.prod_primeFactors_of_squarefree hsn
  have hmem : s.natAbs.primeFactors ∈ ({2, 3} : Finset ℕ).powerset := Finset.mem_powerset.mpr hpf
  have hpw : ({2, 3} : Finset ℕ).powerset = {∅, {2}, {3}, {2, 3}} := by decide
  rw [hpw] at hmem
  have hcases : s.natAbs = 1 ∨ s.natAbs = 2 ∨ s.natAbs = 3 ∨ s.natAbs = 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h <;> rw [h] at hprod <;> simp at hprod <;> omega
  have hsv : s = -1 ∨ s = 2 ∨ s = -2 ∨ s = 3 ∨ s = 6 ∨ s = -6 := by omega
  rcases hsv with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨p, hp, hnp, hpm⟩ := exists_prime_gt_mod n 24 7 (by norm_num) (by norm_num)
    have := jacobi_neg_one_class_7 p hp (by simpa using hpm)
    exact ⟨p, hp, hnp, by omega, this.1⟩
  · obtain ⟨p, hp, hnp, hpm⟩ := exists_prime_gt_mod n 24 13 (by norm_num) (by norm_num)
    have := jacobi_class_13 p hp (by simpa using hpm)
    exact ⟨p, hp, hnp, by omega, this.1⟩
  · obtain ⟨p, hp, hnp, hpm⟩ := exists_prime_gt_mod n 24 13 (by norm_num) (by norm_num)
    have := jacobi_class_13 p hp (by simpa using hpm)
    exact ⟨p, hp, hnp, by omega, this.2.1⟩
  · obtain ⟨p, hp, hnp, hpm⟩ := exists_prime_gt_mod n 24 7 (by norm_num) (by norm_num)
    have := jacobi_neg_one_class_7 p hp (by simpa using hpm)
    exact ⟨p, hp, hnp, by omega, this.2.1⟩
  · obtain ⟨p, hp, hnp, hpm⟩ := exists_prime_gt_mod n 24 7 (by norm_num) (by norm_num)
    have := jacobi_neg_one_class_7 p hp (by simpa using hpm)
    refine ⟨p, hp, hnp, by omega, ?_⟩
    have e : jacobiSym 6 p = jacobiSym 2 p * jacobiSym 3 p := by
      rw [← jacobiSym.mul_left]; norm_num
    rw [e, this.2.1, this.2.2]; simp
  · obtain ⟨p, hp, hnp, hpm⟩ := exists_prime_gt_mod n 24 13 (by norm_num) (by norm_num)
    have := jacobi_class_13 p hp (by simpa using hpm)
    refine ⟨p, hp, hnp, by omega, ?_⟩
    have e : jacobiSym (-6) p = jacobiSym (-2) p * jacobiSym 3 p := by
      rw [← jacobiSym.mul_left]; norm_num
    rw [e, this.2.1, this.2.2]; simp

/-- If `d ≠ 0` is a square modulo every prime `p ≡ 1 (mod 3)`, then `d` or `-3 d` is a square in `ℤ`. -/
theorem isSquare_or_isSquare_neg_three_mul (d : ℤ) (hd : d ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p % 3 = 1 → IsSquare (d : ZMod p)) :
    IsSquare d ∨ IsSquare (-3 * d) := by
  obtain ⟨m, s, hms, hs⟩ := exists_sq_mul_squarefree d
  have hm0 : m ≠ 0 := by rintro rfl; simp at hms; exact hd hms.symm
  by_cases h1 : s = 1
  · left; exact ⟨m, by rw [← hms, h1]; ring⟩
  by_cases h3 : s = -3
  · right; exact ⟨3 * m, by rw [← hms, h3]; ring⟩
  exfalso
  obtain ⟨p, hp, hnp, hp3, hJ⟩ := exists_prime_nonsq s hs h1 h3 (d.natAbs + m.natAbs)
  haveI : Fact p.Prime := ⟨hp⟩
  have hns : ¬ IsSquare (s : ZMod p) := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hJ
  have hmp : (m : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have h5 : p ∣ m.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h0
      simpa using this
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm0) h5
    omega
  obtain ⟨t, ht⟩ := h p hp hp3
  apply hns
  refine ⟨t / m, ?_⟩
  have : (d : ZMod p) = (m : ZMod p) ^ 2 * s := by rw [← hms]; push_cast; ring
  rw [this] at ht
  field_simp
  linear_combination ht

end AbsoluteProfiniteRigidity.Submission.D1
