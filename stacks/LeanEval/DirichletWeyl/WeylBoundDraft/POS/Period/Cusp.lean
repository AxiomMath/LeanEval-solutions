module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

set_option maxSynthPendingDepth 3

/-!
# POS shim period, R4: every disc-1 vector has a `c = 0` representative

See `BLUEPRINT-POS-SHIM.md` §2, R4.  For `N = p^k` (`k ≥ 1`) and `X = (A/2, B/N, N c')`
(`A² + 4Bc' = 1`, i.e. `a² + bc = ¼`), the two eigen-lines of `X` have the cusps `(j+1)/(Nc')`, `j/(Nc')` as
slopes, and `j, j+1` are not both divisible by `p`; the cusp with numerator prime to `p` is `Γ₀(N)`-equivalent
to `∞`.  Hence `X` is `Γ₀(N)`-conjugate to a vector with `c = 0` (and then `a = ±½`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Period

open Matrix

/-- The disc-1 vector `X = (A/2, B/N, N c')` as a rational trace-zero matrix. -/
def discOneMatrix (N : ℕ) (A B c' : ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![(A : ℚ) / 2, (B : ℚ) / N; (N : ℚ) * c', -((A : ℚ) / 2)]

/-- Core step: if an eigenline of `X` is spanned by `(m, N c')` with `gcd(m, N) = 1`, then a
`Γ₀(N)` matrix `γ` conjugates `X` to a matrix with vanishing lower-left entry. -/
theorem exists_gamma0_conj_of_coprime (N : ℕ) (hN : 1 < N) (A B c' m : ℤ) (s : ℚ)
    (h : A ^ 2 + 4 * B * c' = 1) (hs : s ^ 2 = 1) (hm : 2 * (m : ℚ) = A + s)
    (hc : IsCoprime m (N : ℤ)) :
    ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, γ.det = 1 ∧ (N : ℤ) ∣ γ 1 0 ∧
      (γ.map (Int.cast : ℤ → ℚ) * discOneMatrix N A B c' * (γ.adjugate.map (Int.cast : ℤ → ℚ))) 1 0 = 0 := by
  have hN0 : (N : ℚ) ≠ 0 := by positivity
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h1 : IsUnit (N : ℤ) := isCoprime_zero_left.mp hc
    have := Int.isUnit_iff.mp h1
    omega
  obtain ⟨g0, x, y, hg0, hxy, hx0, hy0⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left (N * c') hm0)
  set g : ℤ := (g0 : ℤ) with hg
  have hgpos : 0 < g := by rw [hg]; exact_mod_cast hg0
  have hx : m = g * x := by rw [hx0]; ring
  have hy : (N : ℤ) * c' = g * y := by rw [hy0]; ring
  have hcop : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hxy
  have hgN : IsCoprime g (N : ℤ) := hc.of_isCoprime_of_dvd_left ⟨x, hx⟩
  have hNy : (N : ℤ) ∣ y := by
    have : (N : ℤ) ∣ g * y := ⟨c', by rw [← hy]⟩
    exact hgN.symm.dvd_of_dvd_mul_left this
  obtain ⟨α, β, hαβ⟩ := hcop
  refine ⟨!![α, β; -y, x], ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]; linarith
  · simpa using hNy.neg_right
  · have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have hxq : (g : ℚ) * x = m := by exact_mod_cast hx.symm
    have hyq : (g : ℚ) * y = N * c' := by exact_mod_cast hy.symm
    have hh : (A : ℚ) ^ 2 + 4 * B * c' = 1 := by exact_mod_cast h
    simp only [discOneMatrix, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    have hx' : (x : ℚ) = m / g := (eq_div_iff hgq).mpr (by linarith)
    have hy' : (y : ℚ) = N * c' / g := (eq_div_iff hgq).mpr (by linarith)
    have hmq : (m : ℚ) = (A + s) / 2 := by linarith
    push_cast
    rw [hx', hy', hmq]
    have key : ((-(N * c' / (g:ℚ)) * (A / 2) + (A + s) / 2 / g * (N * c')) * ((A + s) / 2 / g) +
      (-(N * c' / (g:ℚ)) * (B / N) + (A + s) / 2 / g * -(A / 2)) * - -(N * c' / (g:ℚ))) =
      N * c' / (g:ℚ) ^ 2 * ((s ^ 2 - 1) / 4 + (1 - A ^ 2 - 4 * B * c') / 4) := by
      field_simp
      ring
    rw [key, hs, ← hh]; ring

/-- **R4.**  For `N = p^k` (`k ≥ 1`) every disc-1 vector `X = (A/2, B/N, N c')` (`A² + 4Bc' = 1`) is conjugate
under `Γ₀(N)` to a vector with vanishing `c`-coordinate (lower-left entry `0`; then `a = ±½`). -/
theorem exists_gamma0_conj_c_zero (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) (A B c' : ℤ)
    (h : A ^ 2 + 4 * B * c' = 1) :
    ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, γ.det = 1 ∧ ((p ^ k : ℕ) : ℤ) ∣ γ 1 0 ∧
      (γ.map (Int.cast : ℤ → ℚ) * discOneMatrix (p ^ k) A B c' *
        (γ.adjugate.map (Int.cast : ℤ → ℚ))) 1 0 = 0 := by
  have hN : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.out.one_lt
  obtain ⟨t, ht⟩ : ∃ t, A = 2 * t + 1 := by
    rcases Int.even_or_odd A with ⟨u, hu⟩ | ⟨t, ht⟩
    · exfalso
      subst hu
      have : 2 * (2 * u ^ 2 + 2 * B * c') = 1 := by linear_combination h
      omega
    · exact ⟨t, ht⟩
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have cop : ∀ m : ℤ, ¬ (p : ℤ) ∣ m → IsCoprime m ((p ^ k : ℕ) : ℤ) := by
    intro m hm
    push_cast
    exact ((Irreducible.coprime_iff_not_dvd hpz.irreducible).mpr hm).symm.pow_right
  by_cases h1 : (p : ℤ) ∣ t + 1
  · refine exists_gamma0_conj_of_coprime (p ^ k) hN A B c' t (-1) h (by norm_num) ?_ (cop t ?_)
    · rw [ht]; push_cast; ring
    · intro ht'
      exact hpz.not_dvd_one ((Int.dvd_add_right ht').mp (by simpa [add_comm] using h1))
  · refine exists_gamma0_conj_of_coprime (p ^ k) hN A B c' (t + 1) 1 h (by norm_num) ?_ (cop _ h1)
    rw [ht]; push_cast; ring

end DirichletWeylBound.POS.Period
