module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.Ordinary
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.Mass
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.Supersingular
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.HurwitzPrimeSq
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.OutsideHasse

set_option maxSynthPendingDepth 3

/-!
# The lower bound `(q-1)/2 · hurwitzP p (4q - t²) ≤ traceCount t` for every `t` (node C-L)

Cases: `t² > 4q` (right side `0`, C-H1); `p ∤ t` (then `t² < 4q`, `hurwitzP = H`: L-O);
`p ∣ t`: `t = 0` (L-SS1), `t² = q` (L-SS2), `t² = 4q` (L-SS3), otherwise the right side is `0`
(C-P2).
-/

@[expose] public section

namespace RamanujanPetersson

/-- **Node C-L.** -/
theorem hurwitzP_le_traceCount (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) ≤
      (traceCount (GaloisField p n) t : ℚ) := by
  by_cases hlt : 4 * (p : ℤ) ^ n < t ^ 2
  · rw [hurwitzP_of_neg p Fact.out _ (by omega)]
    simp
  push Not at hlt
  by_cases hpt : (p : ℤ) ∣ t
  · by_cases h0 : t = 0
    · subst h0
      have := traceCount_zero_ge p hp5 n hn
      simpa using this
    by_cases h1 : t ^ 2 = (p : ℤ) ^ n
    · exact traceCount_ge_of_sq_eq p hp5 n hn t h1
    by_cases h2 : t ^ 2 = 4 * (p : ℤ) ^ n
    · have := traceCount_ge_of_sq_eq_four_mul p hp5 n hn t h2
      rwa [show 4 * (p : ℤ) ^ n - t ^ 2 = 0 by omega]
    rw [hurwitzP_eq_zero_of_dvd p Fact.out hp5 n hn t hpt hlt h0 h1 h2]
    simp
  · have hne : t ^ 2 ≠ 4 * (p : ℤ) ^ n := by
      intro h
      apply hpt
      have : (p : ℤ) ∣ t ^ 2 := by
        rw [h]; exact Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      exact Int.Prime.dvd_pow' (p := p) Fact.out this
    have hlt' : t ^ 2 < 4 * (p : ℤ) ^ n := lt_of_le_of_ne hlt hne
    have hnd : ¬ (p : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 := by
      intro hd
      apply hpt
      have h1 : (p : ℤ) ∣ 4 * (p : ℤ) ^ n - t ^ 2 := (dvd_pow_self (p : ℤ) (by norm_num)).trans hd
      have h2 : (p : ℤ) ∣ 4 * (p : ℤ) ^ n := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
      have : (p : ℤ) ∣ t ^ 2 := by
        have := dvd_sub h2 h1
        simpa using this
      exact Int.Prime.dvd_pow' (p := p) Fact.out this
    have := traceCount_ge_ordinary p hp5 n hn t hpt hlt'
    unfold hurwitzP
    rwa [if_neg hnd, sub_zero]


end RamanujanPetersson
