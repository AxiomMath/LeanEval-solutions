module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.TotientConvolution

open Complex ArithmeticFunction

/-- Euler's totient as a complex arithmetic function. -/
def totientAF : ArithmeticFunction ℂ := ⟨fun n => (n.totient : ℂ), by simp⟩

theorem totientAF_multiplicative : totientAF.IsMultiplicative := by
  refine ⟨by simp [totientAF], ?_⟩
  intro m n h
  change ((m*n).totient : ℂ) = (m.totient : ℂ)*(n.totient : ℂ)
  rw [Nat.totient_mul h, Nat.cast_mul]

/-- The normalized local counting coefficient at level q. -/
def normalizedTotient (q : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => ((q*n).totient : ℂ)/(q.totient : ℂ), by simp⟩

theorem totient_ne_zero (q : ℕ) [NeZero q] : (q.totient : ℂ) ≠ 0 := by
  exact_mod_cast (NeZero.ne q.totient)

theorem normalizedTotient_multiplicative (q : ℕ) [NeZero q] :
    (normalizedTotient q).IsMultiplicative := by
  refine ⟨by simp [normalizedTotient, totient_ne_zero q], ?_⟩
  intro m n h
  have H := totientAF_multiplicative.lcm_apply_mul_gcd_apply (x := q*m) (y := q*n)
  rw [Nat.lcm_mul_left, Nat.gcd_mul_left, h.gcd_eq_one, mul_one,
    Nat.Coprime.lcm_eq_mul h] at H
  change ((q*(m*n)).totient : ℂ)*(q.totient : ℂ) =
    ((q*m).totient : ℂ)*((q*n).totient : ℂ) at H
  change ((q*(m*n)).totient : ℂ)/(q.totient : ℂ) =
    (((q*m).totient : ℂ)/(q.totient : ℂ))*(((q*n).totient : ℂ)/(q.totient : ℂ))
  field_simp [totient_ne_zero q]
  exact H

/-- Principal character as an arithmetic function, with the zero term suppressed. -/
def principalAF (q : ℕ) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n => (1 : DirichletCharacter ℂ q) n)

theorem principalAF_multiplicative (q : ℕ) : (principalAF q).IsMultiplicative :=
  DirichletCharacter.isMultiplicative_toArithmeticFunction _

/-- At primes dividing the level the normalized totient has the full prime-power factor. -/
theorem normalizedTotient_prime_pow_dvd {q p : ℕ} [NeZero q]
    (hp : p.Prime) (hd : p ∣ q) (k : ℕ) :
    normalizedTotient q (p^k) = (p^k : ℕ) := by
  have h : (q*p^k).totient = q.totient*p^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, show q*(p^k*p)=p*(q*p^k) by ring,
        Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_left hd _), ih]
      ring
  change ((q*p^k).totient : ℂ)/(q.totient : ℂ) = _
  rw [h, Nat.cast_mul, mul_div_cancel_left₀ _ (totient_ne_zero q)]

/-- Away from the level the local factor is the ordinary totient. -/
theorem normalizedTotient_prime_pow_not_dvd {q p : ℕ} [NeZero q]
    (hp : p.Prime) (hd : ¬p ∣ q) (k : ℕ) :
    normalizedTotient q (p^k) = ((p^k).totient : ℂ) := by
  have h : q.Coprime (p^k) := ((hp.coprime_iff_not_dvd.mpr hd).symm).pow_right k
  change ((q*p^k).totient : ℂ)/(q.totient : ℂ) = _
  rw [Nat.totient_mul h, Nat.cast_mul, mul_div_cancel_left₀ _ (totient_ne_zero q)]

/-- The normalized coefficient agrees with totient at numbers coprime to the level. -/
theorem normalizedTotient_of_coprime {q n : ℕ} [NeZero q] (h : q.Coprime n) :
    normalizedTotient q n = (n.totient : ℂ) := by
  change ((q*n).totient : ℂ)/(q.totient : ℂ) = _
  rw [Nat.totient_mul h, Nat.cast_mul, mul_div_cancel_left₀ _ (totient_ne_zero q)]

theorem principalAF_of_coprime {q n : ℕ} (hn : n ≠ 0) (h : n.Coprime q) :
    principalAF q n = 1 := by
  change (if n = 0 then 0 else (1 : DirichletCharacter ℂ q) n) = _
  rw [ite_eq_right hn]
  exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h)

theorem principalAF_of_not_coprime {q n : ℕ} (h : ¬n.Coprime q) :
    principalAF q n = 0 := by
  by_cases hn : n = 0
  · subst n; exact (principalAF q).map_zero
  change (if n = 0 then 0 else (1 : DirichletCharacter ℂ q) n) = _
  rw [ite_eq_right hn]
  exact MulChar.map_nonunit _ (fun H => h ((ZMod.isUnit_iff_coprime n q).mp H))

/-- At a prime dividing the level, only the unit divisor contributes to convolution. -/
theorem convolution_prime_pow_dvd {q p : ℕ} [NeZero q]
    (hp : p.Prime) (hd : p ∣ q) (k : ℕ) :
    (normalizedTotient q * principalAF q) (p^k) = (p^k : ℕ) := by
  classical
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b => normalizedTotient q a * principalAF q b),
    Nat.sum_divisors_prime_pow hp]
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.div_one]
    rw [principalAF_of_coprime one_ne_zero (Nat.coprime_one_left q), mul_one,
      normalizedTotient_prime_pow_dvd hp hd]
  · intro i hi hi0
    have H : ¬(p^i).Coprime q := by
      intro hc
      have hp1 : p ∣ 1 := hc ▸ Nat.dvd_gcd (dvd_pow_self p hi0) hd
      exact hp.not_dvd_one hp1
    rw [principalAF_of_not_coprime H, mul_zero]
  · simp

/-- Away from the level, convolution reduces to the classical divisor sum of totients. -/
theorem convolution_of_coprime {q n : ℕ} [NeZero q] (hn : n ≠ 0)
    (h : q.Coprime n) : (normalizedTotient q * principalAF q) n = (n : ℂ) := by
  classical
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => normalizedTotient q a * principalAF q b)]
  calc
    ∑ d ∈ n.divisors, normalizedTotient q d * principalAF q (n/d) =
        ∑ d ∈ n.divisors, (d.totient : ℂ) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := (Nat.mem_divisors.mp hd).1
      rw [normalizedTotient_of_coprime (h.of_dvd_right hd'),
        principalAF_of_coprime (Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_dvd_of_pos hd' (Nat.pos_of_ne_zero hn)).ne',
          Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd'⟩)
          ((h.of_dvd_right (Nat.div_dvd_of_dvd hd')).symm), mul_one]
    _ = (n : ℂ) := by exact_mod_cast Nat.sum_totient n

/-- The exact Dirichlet convolution giving the scattering Euler factors. -/
theorem normalizedTotient_convolution (q : ℕ) [NeZero q] :
    normalizedTotient q * principalAF q = (ArithmeticFunction.id : ArithmeticFunction ℕ) := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((normalizedTotient_multiplicative q).mul (principalAF_multiplicative q)) _
    ArithmeticFunction.isMultiplicative_id.natCast).mpr
  intro p k hp
  change (normalizedTotient q * principalAF q) (p^k) = (p^k : ℕ)
  by_cases hd : p ∣ q
  · exact convolution_prime_pow_dvd hp hd k
  · exact convolution_of_coprime (pow_ne_zero _ hp.ne_zero)
      (((hp.coprime_iff_not_dvd.mpr hd).symm).pow_right k)

end DirichletWeylBound.TotientConvolution
