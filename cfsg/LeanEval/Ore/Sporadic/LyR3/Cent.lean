module

public import LeanEval.Ore.Sporadic.Local.CyclicLyModel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Ly: `C(z) = ⟨z⟩` for `z` of order 67 and 37 from a `67:22` / `37:18` normaliser witness

With a witness the Sylow arithmetic absorbs more primes than in `CyclicLyModel` (no `3`-exclusion):
* 67 with `22 ∣ ord_67(k)`: absorbs `{3, 7, 11, 31}`; needs the exclusions of 2, 5, 37.
* 37 with `9 ∣ ord_37(k)`: absorbs `{3, 7}`; needs the exclusions of 2, 5, 11, 31, 67.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Cyclic.LyModel

open Subgroup CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore.Cyclic
open CFSG.LeanEval.Ore.Cyclic.FixCount CFSG.LeanEval.Ore.Cyclic.LyFix

theorem hpr (v : J) (hv : (orderOf v).Prime) : orderOf v = 2 ∨ orderOf v = 3 ∨ orderOf v = 5 ∨
    orderOf v = 7 ∨ orderOf v = 11 ∨ orderOf v = 31 ∨ orderOf v = 37 ∨ orderOf v = 67 :=
  prime_dvd_nLy hv (hG ▸ orderOf_dvd_natCard v)

/-- no involution or element of order 5 commutes with an element of order 31, 37 or 67 -/
theorem excl25 {u z : J} (hz : orderOf z = 31 ∨ orderOf z = 37 ∨ orderOf z = 67)
    (hu : orderOf u = 2 ∨ orderOf u = 5) : ¬ Commute u z := by
  intro hc
  have hbig : ∀ n : ℕ, Nat.Coprime (31 * 37 * 67) n → ¬ orderOf z ∣ n := by
    intro n hn hd
    have hp : orderOf z ∣ 31 * 37 * 67 := by
      rcases hz with e | e | e <;> rw [e] <;> norm_num
    have h1 := Nat.dvd_gcd hp hd
    rw [hn.gcd_eq_one, Nat.dvd_one] at h1
    rcases hz with e | e | e <;> omega
  have hdz : orderOf z ∣ Nat.card (centralizer ({u} : Set J)) := orderOf_dvd_card_centralizer_of_commute hc
  rcases hu with e | e
  · obtain ⟨x, hx⟩ := involution_centralizer_fusion_generator.2 u e
    rw [← hx, card_centralizer_conj, full_involution_centralizer.2] at hdz
    exact hbig _ (by norm_num) hdz
  · rcases CFSG.RankThree.PartOne.LyFive.lyFive_card_centralizer e with h | h <;>
      rw [h] at hdz <;> exact hbig _ (by norm_num) hdz

/-- `7, 11, 31, 37` vs `67` -/
theorem excl67 {u z : J} (hz : orderOf z = 67)
    (hu : orderOf u = 7 ∨ orderOf u = 11 ∨ orderOf u = 31 ∨ orderOf u = 37) : ¬ Commute u z := by
  have dz := (fixdim z).2.2.2.2 hz
  rcases hu with e | e | e | e
  · exact excl (by norm_num) hz ((fixdim u).1 e) dz (fun f hf => by interval_cases f <;> decide)
  · exact excl (by norm_num) hz ((fixdim u).2.1 e) dz (fun f hf => by interval_cases f <;> decide)
  · exact excl (by norm_num) hz ((fixdim u).2.2.1 e) dz (fun f hf => by interval_cases f <;> decide)
  · exact excl (by norm_num) hz ((fixdim u).2.2.2.1 e) dz (fun f hf => by interval_cases f <;> decide)

/-- `11` vs `37` -/
theorem excl37_11 {u z : J} (hz : orderOf z = 37) (hu : orderOf u = 11) : ¬ Commute u z :=
  excl (by norm_num) hz ((fixdim u).2.1 hu) ((fixdim z).2.2.2.1 hz) (fun f hf => by
    interval_cases f <;> decide)

/-- **`C(z) = ⟨z⟩` for `z` of order 67**, from a `67:22` normaliser witness.  Unconditional. -/
theorem card_centralizer_67 {z x : J} (hz : orderOf z = 67) (hx : x * z * x⁻¹ = z ^ 27) :
    Nat.card (centralizer ({z} : Set J)) = 67 := by
  have he0 : 22 ∣ orderOf ((27 : ℕ) : ZMod 67) := by
    rw [orderOf_zmod_eq (p := 67) (k := 27) (e := 22) (by norm_num) (by decide +kernel) (by decide +kernel)]
  refine card_centralizer_eq_of_arith (by norm_num) hz hG (by decide +kernel) hx he0
    [(67, 1), (3, 7), (7, 1), (11, 1), (31, 1)]
    (by intro qa h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro v hv hc
  rcases hpr v hv with e | e | e | e | e | e | e | e
  · exact absurd hc (excl25 (Or.inr (Or.inr hz)) (Or.inl e))
  · rw [e]; decide +kernel
  · exact absurd hc (excl25 (Or.inr (Or.inr hz)) (Or.inr e))
  · rw [e]; decide +kernel
  · rw [e]; decide +kernel
  · rw [e]; decide +kernel
  · exact absurd hc (excl67 hz (Or.inr (Or.inr (Or.inr e))))
  · rw [e]; decide +kernel

/-- **`C(z) = ⟨z⟩` for `z` of order 37**, from a `37:18` normaliser witness, given the exclusion of 31
(`h31`) and of 67 (`excl67`). -/
theorem card_centralizer_37 {z x : J} {k : ℕ} (hz : orderOf z = 37) (hx : x * z * x⁻¹ = z ^ k)
    (hk : 9 ∣ orderOf (k : ZMod 37))
    (h31 : ∀ u : J, orderOf u = 31 → ¬ Commute u z) :
    Nat.card (centralizer ({z} : Set J)) = 37 := by
  refine card_centralizer_eq_of_arith (by norm_num) hz hG (by decide +kernel) hx hk
    [(37, 1), (3, 7), (7, 1)]
    (by intro qa h; simp at h; rcases h with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  intro v hv hc
  rcases hpr v hv with e | e | e | e | e | e | e | e
  · exact absurd hc (excl25 (Or.inr (Or.inl hz)) (Or.inl e))
  · rw [e]; decide +kernel
  · exact absurd hc (excl25 (Or.inr (Or.inl hz)) (Or.inr e))
  · rw [e]; decide +kernel
  · exact absurd hc (excl37_11 hz e)
  · exact absurd hc (h31 v e)
  · rw [e]; decide +kernel
  · exact absurd hc.symm (excl67 (by exact e) (Or.inr (Or.inr (Or.inr hz))))

end CFSG.LeanEval.Ore.Cyclic.LyModel
