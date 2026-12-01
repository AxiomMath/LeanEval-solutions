module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumIntermediate
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimePrincipalSum

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.RamanujanPrimeSquare

open Complex CompleteCharacterSumTrivial CompleteCharacterSumIntermediate PrimeSquare

variable {p : ℕ} [Fact p.Prime]

/-- Exact prime Ramanujan sum, including the zero frequency. -/
theorem prime_value (a : ZMod p) : ramanujan a = (if a = 0 then (p : ℂ) else 0) - 1 := by
  classical
  rw [ramanujan_eq_sum]
  have he (x : ZMod p) : (1 : DirichletCharacter ℂ p) x * ZMod.stdAddChar (a*x) =
      ZMod.stdAddChar (a*x) - if x = 0 then 1 else 0 := by
    by_cases hx : x = 0
    · simp [hx, MulChar.map_zero]
    · rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx), ite_eq_right hx]; ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, stdAddChar_sum]
  simp

/-- The prime-square principal character is the principal residue-field character. -/
theorem principal_reduction_apply (x : ZMod (p^2)) :
    (1 : DirichletCharacter ℂ (p^2)) x = (1 : DirichletCharacter ℂ p) (reduction p x) := by
  simpa only [inducedAux, map_one] using inducedAux_apply (1 : DirichletCharacter ℂ p) x

/-- A nondivisible frequency has zero Ramanujan sum modulo p². -/
theorem square_zero {a : ZMod (p^2)} (ha : reduction p a ≠ 0) : ramanujan a = 0 := by
  rw [ramanujan_eq_sum, sum_digits]
  simp_rw [principal_reduction_apply, map_add, reduction_liftDigit, reduction_increment, add_zero,
    mul_add, AddChar.map_add_eq_mul, mul_increment, stdAddChar_increment, ←mul_assoc,
    ←Finset.mul_sum, stdAddChar_sum, ite_eq_right ha, mul_zero, Finset.sum_const_zero]

/-- At a principal increment, the prime-square sum is p times the prime sum. -/
theorem square_increment (a : ZMod p) :
    ramanujan (principalIncrement p a) = (p : ℂ) * ramanujan a := by
  rw [ramanujan_eq_sum]
  simp_rw [principal_reduction_apply, mul_comm (principalIncrement p a), mul_increment,
    stdAddChar_increment]
  rw [sum_reduction (fun x : ZMod p => (1 : DirichletCharacter ℂ p) x * ZMod.stdAddChar (x*a))]
  congr 1
  rw [ramanujan_eq_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm x a]

/-- Complete residue-wise formula for the prime-square Ramanujan sum. -/
theorem square_value (a : ZMod (p^2)) :
    ramanujan a = if a = 0 then (p : ℂ)^2-p else if reduction p a = 0 then -(p : ℂ) else 0 := by
  classical
  by_cases ha : reduction p a = 0
  · obtain ⟨b,rfl⟩ := exists_increment a ha
    rw [square_increment, prime_value]
    by_cases hb : b = 0
    · subst b; simp [map_zero]; ring
    · have hh : principalIncrement p b ≠ 0 := by
        intro h; apply hb; apply increment_injective; simpa using h
      rw [ite_eq_right hh, reduction_increment, ite_eq_left rfl, ite_eq_right hb]
      ring
  · rw [square_zero ha, ite_eq_right (by intro h; apply ha; simp [h]), ite_eq_right ha]

/-- Uniform elementary bound at all p-power frequencies, with the sharp gcd exponent. -/
theorem norm_prime_natPow_le (n : ℕ) :
    ‖ramanujan ((p : ZMod p)^n)‖ ≤ (p : ℝ)^(min 1 n) := by
  cases n with
  | zero => simp [prime_value]
  | succ n =>
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    simp only [ZMod.natCast_self, zero_pow (Nat.succ_ne_zero _), prime_value, ite_true,
      Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le _)), pow_one]
    rw [←Complex.ofReal_natCast, ←Complex.ofReal_one, ←Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith

theorem norm_square_natPow_le (n : ℕ) :
    ‖ramanujan ((p : ZMod (p^2))^n)‖ ≤ (p : ℝ)^(min 2 n) := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have : Fact (1 < p^2) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by norm_num)⟩
  rcases n with _ | (_ | n)
  · simp [square_value]
  · have hpne : (p : ZMod (p^2)) ≠ 0 := by
      intro hz
      have h := (ZMod.natCast_eq_zero_iff p (p^2)).mp hz
      have hh := Nat.le_of_dvd (Fact.out : p.Prime).pos h
      have ht := (Fact.out : p.Prime).one_lt
      nlinarith
    simp [square_value, hpne, reduction]
  · have hz : (p : ZMod (p^2))^(n+2) = 0 := by
      exact ZMod.natCast_pow_eq_zero_of_le p (by omega)
    rw [hz, square_value, ite_eq_left rfl, Nat.min_eq_left (by omega)]
    have he : (p : ℂ)^2-p = (((p : ℝ)^2-p : ℝ) : ℂ) := by push_cast; rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by nlinarith)]
    nlinarith

end DirichletWeylBound.RamanujanPrimeSquare
