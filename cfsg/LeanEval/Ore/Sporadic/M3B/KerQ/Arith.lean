module

public import LeanEval.Ore.Sporadic.M3B.KerQ.Embed

/-!
# P11 (arithmetic): `3^7 ∤ |GL_r(p)|` for `p^r ∣ N0`, `p` odd, `p ≠ 3`

`N0 = |M| / (3^13 · 2 · |Suz|)`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B.KerQ

/-- `|M| / (3^13 · 2|Suz|)` -/
@[expose] def N0 : ℕ := 2 ^ 32 * 5 ^ 7 * 7 ^ 5 * 11 * 13 ^ 2 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71

theorem tableOK : ∀ p ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71} : Finset ℕ),
    ∀ r < 64, 0 < r → p ^ r ∣ N0 → ¬ 3 ^ 7 ∣ ∏ i ∈ Finset.range r, (p ^ r - p ^ i) := by
  decide +kernel

theorem primeFactors_N0 : N0.primeFactors =
    {2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71} := by
  decide +kernel

theorem N0_lt : N0 < 5 ^ 64 := by decide +kernel

theorem no_gl (p r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hr : 0 < r) (hd : p ^ r ∣ N0) :
    ¬ 3 ^ 7 ∣ ∏ i : Fin r, (p ^ r - p ^ (i : ℕ)) := by
  have hpd : p ∣ N0 := (dvd_pow_self p hr.ne').trans hd
  have hpm : p ∈ N0.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpd, by unfold N0; norm_num⟩
  rw [primeFactors_N0] at hpm
  have hp5 : 5 ≤ p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpm
    omega
  have hr64 : r < 64 := by
    have h1 : p ^ r ≤ N0 := Nat.le_of_dvd (by unfold N0; norm_num) hd
    have h2 : 5 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp5 r
    by_contra hge
    have h3 : 5 ^ 64 ≤ 5 ^ r := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hge)
    have := N0_lt
    omega
  have hmem : p ∈ ({5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpm ⊢
    omega
  rw [Fin.prod_univ_eq_prod_range (fun i => p ^ r - p ^ i) r]
  exact tableOK p hmem r hr64 hr hd

end CFSG.LeanEval.Ore.M3B.KerQ
