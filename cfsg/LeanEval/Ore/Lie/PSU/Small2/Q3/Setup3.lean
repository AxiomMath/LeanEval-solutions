module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.Alpha
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Field

/-!
Setup for a field with 9 elements: characteristic 3, a root `θ` of `X² = X + 1`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

variable {K : Type} [Field K] [Finite K]

theorem charP_three (hK : Nat.card K = 3 ^ 2) : CharP K 3 := by
  haveI := Fintype.ofFinite K
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  obtain ⟨n, hpn, hcard⟩ := FiniteField.card K p
  rw [Nat.card_eq_fintype_card, hcard] at hK
  have hdvd : p ∣ 3 ^ 2 := by
    rw [← hK]; exact dvd_pow_self p (PNat.ne_zero n)
  have : p ∣ 3 := (Nat.Prime.dvd_of_dvd_pow hpn hdvd)
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hpn Nat.prime_three).1 this
  rw [hp3] at hp
  exact hp

theorem exists_theta (hK : Nat.card K = 3 ^ 2) : ∃ θ : K, θ ^ 2 = θ + 1 := by
  haveI := charP_three hK
  obtain ⟨g, h1, hg⟩ := exists_gen (K := K) (q := 3) hK (le_refl 3)
  have h4 : g ^ 4 ≠ 1 := hg 4 (by norm_num) (by norm_num)
  have h8 : ((g : K) ^ 4) ^ 2 = 1 := by
    have : g ^ 8 = 1 := by simpa using h1
    have h' : ((g ^ 8 : Kˣ) : K) = 1 := by rw [this]; rfl
    simpa [← pow_mul] using h'
  have h4' : (g : K) ^ 4 = -1 := by
    have hx : ((g : K) ^ 4 - 1) * ((g : K) ^ 4 + 1) = 0 := by linear_combination h8
    rcases mul_eq_zero.1 hx with h | h
    · exfalso
      apply h4
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      exact sub_eq_zero.1 h
    · exact eq_neg_of_add_eq_zero_left h
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have hprod : ((g : K) ^ 2 - g - 1) * ((g : K) ^ 2 + g - 1) = 0 := by
    linear_combination h4' + (-(g : K) ^ 2) * h3
  rcases mul_eq_zero.1 hprod with h | h
  · exact ⟨g, by linear_combination h⟩
  · exact ⟨-g, by linear_combination h⟩

end CFSG.LeanEval.Ore.SUn.Small2.Q3
