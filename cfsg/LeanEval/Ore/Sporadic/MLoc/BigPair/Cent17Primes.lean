module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.GmatInputs
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Block13_17
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words17
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Facts11
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent5B
public import LeanEval.Ore.Sporadic.MLoc.BigPair.G19Gmat
public import LeanEval.Ore.Sporadic.MLoc.BigPair.H3147
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Words23
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-! `cent17_primes` (leaf of `P13_17.lean`) -/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated (Gmat)

/-- The centraliser of `y` (order 17) in `Gmat` only has the primes `2,3,7,13,17`
(pair results `(r,17)` for `r ∈ {5,11,19,23,29,31,41,47,59,71}`). -/
theorem cent17_primes (y : Gmat) (hy : orderOf y = 17) :
    ∀ w : Gmat, w * y = y * w → ∀ r : ℕ, r.Prime → r ∣ orderOf w →
      r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 13 ∨ r = 17 := by
  intro w hw r hr hrw
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hMdvd : r ∣ Nat.card Gmat := hrw.trans (orderOf_dvd_natCard w)
  rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder] at hMdvd
  have hM : r ∣ 2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 7 ^ 6 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 *
      29 * 31 * 41 * 47 * 59 * 71 := by
    simpa [CFSG.Open.monsterOrder] using hMdvd
  have hpr : ∀ q : ℕ, q.Prime → r ∣ q → r = q := fun q hq h =>
    (Nat.prime_dvd_prime_iff_eq hr hq).1 h
  simp only [hr.dvd_mul] at hM
  have hM' : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨
      r = 29 ∨ r = 31 ∨ r = 41 ∨ r = 47 ∨ r = 59 ∨ r = 71 := by
    rcases hM with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    all_goals first
      | (have := hr.dvd_of_dvd_pow h; have := hpr _ (by norm_num) this; omega)
      | (have := hpr _ (by norm_num) h; omega)
  have hu : orderOf (w ^ (orderOf w / r)) = r := orderOf_pow_orderOf_div (orderOf_pos w).ne' hrw
  set u := w ^ (orderOf w / r) with hu_def
  have huy : u * y = y * u := (Commute.pow_left (show Commute w y from hw) _).eq
  have key : r ≠ 17 → orderOf (u * y) = r * 17 := by
    intro h17
    rw [(Commute.orderOf_mul_eq_mul_orderOf_of_coprime huy (by
      rw [hu, hy]; exact (Nat.coprime_primes hr (by norm_num)).2 h17)), hu, hy]
  have d1 : r ∣ orderOf (u * y) ∧ 17 ∣ orderOf (u * y) ∨ r = 17 := by
    by_cases h17 : r = 17
    · exact Or.inr h17
    · left; rw [key h17]; exact ⟨Dvd.intro _ rfl, Dvd.intro_left _ rfl⟩
  have hnd : ∀ p ∈ bigPrimes, ¬ p ^ 2 ∣ Nat.card Gmat := fun p hp => sq_not_dvd_Gmat hp
  by_cases h17 : r = 17
  · simp [h17]
  obtain ⟨hra, hrb⟩ := d1.resolve_right h17
  set g := u * y
  have h2 : r = 2 ∨ r = 3 ∨ r = 7 ∨ r = 13 ∨ r = 17 ∨ r = 5 ∨ r = 11 ∨ r = 19 ∨ r = 23 ∨
      r = 29 ∨ r = 31 ∨ r = 41 ∨ r = 47 ∨ r = 59 ∨ r = 71 := by omega
  rcases h2 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · exfalso; subst h
    exact not_commute_five_17 cent5BDvd hu hy huy
  · exfalso; subst h
    exact not_commute_eleven (Or.inr (Or.inl rfl)) hu hy huy
  · exfalso; subst h
    exact pair_19 g19Inputs_Gmat (q := 17) (by norm_num) (by norm_num) (by norm_num) hra hrb
  · exfalso; subst h
    exact pair_prime' (p := 23) (q := 17) (r := 11) (by norm_num) (by norm_num) (by norm_num)
      ((hasNormWord_of ny23 orderOf_twelve_23).toDvd (by norm_num))
      (hnd 23 (by simp [bigPrimes])) (hnd 17 (by simp [bigPrimes])) (by decide +kernel)
      (noOrderCommute_eleven (Or.inr (Or.inl rfl))) hra hrb
  · exfalso; subst h
    exact pair_prime' (p := 17) (q := 29) (r := 2) (by norm_num) (by norm_num) (by norm_num)
      hasNormWordDvd_Gmat_17 (hnd 17 (by simp [bigPrimes])) (hnd 29 (by simp [bigPrimes]))
      (by decide +kernel) noInvolCommute_Gmat_29 hrb hra
  · exfalso; subst h
    have := h3147_Gmat g 31 (by simp) 17 (by simp [bigPrimes13']) hra hrb
    omega
  · exfalso; subst h
    exact pair_prime' (p := 17) (q := 41) (r := 2) (by norm_num) (by norm_num) (by norm_num)
      hasNormWordDvd_Gmat_17 (hnd 17 (by simp [bigPrimes])) (hnd 41 (by simp [bigPrimes]))
      (by decide +kernel) noInvolCommute_Gmat_41 hrb hra
  · exfalso; subst h
    have := h3147_Gmat g 47 (by simp) 17 (by simp [bigPrimes13']) hra hrb
    omega
  · exfalso; subst h
    exact pair_prime' (p := 17) (q := 59) (r := 2) (by norm_num) (by norm_num) (by norm_num)
      hasNormWordDvd_Gmat_17 (hnd 17 (by simp [bigPrimes])) (hnd 59 (by simp [bigPrimes]))
      (by decide +kernel) noInvolCommute_Gmat_59 hrb hra
  · exfalso; subst h
    exact pair_prime' (p := 17) (q := 71) (r := 2) (by norm_num) (by norm_num) (by norm_num)
      hasNormWordDvd_Gmat_17 (hnd 17 (by simp [bigPrimes])) (hnd 71 (by simp [bigPrimes]))
      (by decide +kernel) noInvolCommute_Gmat_71 hrb hra

end CFSG.LeanEval.Ore.M.BigPair
