module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.G1329
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Final13Pairs

/-!
# `h13_29`: no element of order `13·29`

`pairs29_of` collects the pair results `(r, 29)` for `r ∈ {17,19,23,31,41,47,59,71}` from the
same inputs as `BP13Inputs` (but without `h13_29`, so there is no circularity), and `h13_29_of`
combines them with the one-prime facts `F2, F5, F7, F11` for `29` and the local fact
`hD3` (`C(y)` contains `u` of order 3 with `|C(u) ∩ C(y)| ≤ 87`) into `no_13_29`.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

variable {M : Type} [Group M] [Finite M]

/-- the pair results `(r, 29)` for the large primes `r` -/
theorem pairs29_of
    (nd : ∀ p ∈ ({17, 19, 23, 29, 31, 41, 47, 59, 71} : Finset ℕ), ¬ p ^ 2 ∣ Nat.card M)
    (w17 : HasNormWordDvd M 17 16) (w23 : HasNormWordDvd M 23 11)
    (w29 : HasNormWordDvd M 29 4) (w41 : HasNormWordDvd M 41 8)
    (w59 : HasNormWordDvd M 59 29) (w71 : HasNormWordDvd M 71 5)
    (f2_29 : NoOrderCommute M 2 29) (f2_59 : NoOrderCommute M 2 59)
    (f2_71 : NoOrderCommute M 2 71) (f11_29 : NoOrderCommute M 11 29)
    (g19 : G19Inputs M)
    (h3147 : ∀ g : M, ∀ p ∈ ({31, 47} : Finset ℕ), ∀ q ∈ bigPrimes13', p ∣ orderOf g →
      q ∣ orderOf g → p = q)
    {r : ℕ} (hr : r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 31 ∨ r = 41 ∨ r = 47 ∨ r = 59 ∨ r = 71)
    {g : M} (hrg : r ∣ orderOf g) (h29 : 29 ∣ orderOf g) : False := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pair_prime' (p := 17) (q := 29) (r := 2) (by norm_num) (by norm_num) (by norm_num) w17
      (nd 17 (by simp)) (nd 29 (by simp)) (by decide +kernel) f2_29 hrg h29
  · exact pair_19 g19 (q := 29) (by norm_num) (by norm_num) (by norm_num) hrg h29
  · exact pair_prime' (p := 23) (q := 29) (r := 11) (by norm_num) (by norm_num) (by norm_num) w23
      (nd 23 (by simp)) (nd 29 (by simp)) (by decide +kernel) f11_29 hrg h29
  · have := h3147 g 31 (by simp) 29 (by simp [bigPrimes13']) hrg h29
    omega
  · exact pair_prime' (p := 41) (q := 29) (r := 2) (by norm_num) (by norm_num) (by norm_num) w41
      (nd 41 (by simp)) (nd 29 (by simp)) (by decide +kernel) f2_29 hrg h29
  · have := h3147 g 47 (by simp) 29 (by simp [bigPrimes13']) hrg h29
    omega
  · exact pair_prime' (p := 29) (q := 59) (r := 2) (by norm_num) (by norm_num) (by norm_num) w29
      (nd 29 (by simp)) (nd 59 (by simp)) (by decide +kernel) f2_59 h29 hrg
  · exact pair_prime' (p := 29) (q := 71) (r := 2) (by norm_num) (by norm_num) (by norm_num) w29
      (nd 29 (by simp)) (nd 71 (by simp)) (by decide +kernel) f2_71 h29 hrg

/-- **`(13,29)`**: no element of order divisible by `13` and `29` in a group of Monster order,
given the pair results with `29`, the one-prime facts, and the 3-local fact `hD3`. -/
theorem h13_29_of
    (hM : Nat.card M = 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 *
      31 * 41 * 47 * 59 * 71)
    (hpair : ∀ r : ℕ, (r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 31 ∨ r = 41 ∨ r = 47 ∨ r = 59 ∨ r = 71) →
      ∀ g : M, r ∣ orderOf g → 29 ∣ orderOf g → False)
    (h2 : NoOrderCommute M 2 29) (h5 : NoOrderCommute M 5 29) (h7 : NoOrderCommute M 7 29)
    (h11 : NoOrderCommute M 11 29)
    (hD3 : ∀ y : M, orderOf y = 29 → ∃ u : M, orderOf u = 3 ∧ u * y = y * u ∧
      Nat.card (Subgroup.centralizer {u} ⊓ Subgroup.centralizer {y} : Subgroup M) ≤ 87) :
    ∀ g : M, 13 ∣ orderOf g → 29 ∣ orderOf g → False := by
  intro g h13 h29
  obtain ⟨y, z, hy, hz, hyz⟩ := exists_yz (G := M) h29 h13
  obtain ⟨u, hu, huy, hD⟩ := hD3 y hy
  refine no_13_29 hM hy hu huy hD ?_ hz hyz.symm.eq
  intro w hw r hr hrw
  by_contra hne
  push Not at hne
  obtain ⟨hr3, hr13, hr29⟩ := hne
  -- an element of order `r` commuting with `y`
  have hwo : orderOf w ≠ 0 := (orderOf_pos w).ne'
  set t := w ^ (orderOf w / r) with ht
  have hto : orderOf t = r := orderOf_pow_orderOf_div hwo hrw
  have hty : t * y = y * t := (Commute.pow_left (show Commute w y from hw) _).eq
  have hrm : r ∣ Nat.card M := hto ▸ orderOf_dvd_natCard t
  rw [hM] at hrm
  have hrp : r ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71} : Finset ℕ) := by
    have P : ∀ q n : ℕ, q.Prime → r ∣ q ^ n → r = q := fun q n hq h =>
      (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)
    have P1 : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h =>
      (Nat.prime_dvd_prime_iff_eq hr hq).mp h
    simp only [hr.dvd_mul] at hrm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hrm with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) |
      h) | h)
    <;> first
      | (obtain rfl := P _ _ (by norm_num) h; simp)
      | (obtain rfl := P1 _ (by norm_num) h; simp)
  have hbig : r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 31 ∨ r = 41 ∨ r = 47 ∨ r = 59 ∨ r = 71 →
      False := by
    intro hb
    have hco : Nat.Coprime (orderOf t) (orderOf y) := by
      rw [hto, hy]; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hm := (Commute.orderOf_mul_eq_mul_orderOf_of_coprime (show Commute t y from hty) hco)
    exact hpair r hb (t * y) (by rw [hm, hto]; exact Dvd.intro _ rfl)
      (by rw [hm, hy]; exact Dvd.intro_left _ rfl)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrp
  rcases hrp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact h2 t y hto hy hty
  · exact hr3 rfl
  · exact h5 t y hto hy hty
  · exact h7 t y hto hy hty
  · exact h11 t y hto hy hty
  · exact hr13 rfl
  · exact hbig (by simp)
  · exact hbig (by simp)
  · exact hbig (by simp)
  · exact hr29 rfl
  all_goals exact hbig (by simp)

end CFSG.LeanEval.Ore.M.BigPair
