module

public import LeanEval.Ore.Sporadic.Local.CyclicLy
public import LeanEval.Ore.Sporadic.Local.CyclicLyFix
public import CFSG.Sporadic.Ly.Primitive
public import CFSG.Sporadic.Schreier.LyR3EFusion
public import CFSG.Sporadic.Schreier.LyCentralizer
public import CFSG.RankThree.PartOne.KS.LyFiveCore
import Mathlib.Tactic.IntervalCases

/-!
# Ly (corpus model `CFSG.Sporadic.Ly.J`): `C(u) = ⟨u⟩` for `u` of order 31, 37, 67

`ly_big_centralizers_J`, from `ly_big_centralizers` with
* 2: every involution is conjugate to `lyz`, `|C(lyz)| = 39916800` (no 31, 37, 67);
* 5: `lyFive_card_centralizer` (`2250000` or `3750`);
* 3: hypothesis `h3` (pending the order-3 classification, s-Ly-3);
* 7, 11, 31, 37 against 67 and 11 against 37: fixed-space counting on `F₅^111`
  (`FixCount.not_commute_of_count`) with the kernel-checked dimensions 15, 11, 3, 3, 1.
-/

public section

namespace CFSG.LeanEval.Ore.Cyclic.LyModel

open Subgroup CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.LeanEval.Ore.Cyclic
open CFSG.LeanEval.Ore.Cyclic.FixCount CFSG.LeanEval.Ore.Cyclic.LyFix

theorem hG : Nat.card J = nLy := card_J

instance : Finite J := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)

theorem dim_of_order {p d : ℕ} (hp : p.Prime) (hnd : ¬ p ^ 2 ∣ nLy) {w : List Int}
    (hw : orderOf (evalWord seedFam w) = p)
    (hd : Module.finrank (ZMod 5) (fixS matHom (evalWord seedFam w)) = d) {u : J}
    (hu : orderOf u = p) : Module.finrank (ZMod 5) (fixS matHom u) = d := by
  rw [finrank_fixS_of_order matHom hp (hG ▸ hnd) hw hu, hd]

theorem fixdim (u : J) :
    (orderOf u = 7 → Module.finrank (ZMod 5) (fixS matHom u) = 15) ∧
    (orderOf u = 11 → Module.finrank (ZMod 5) (fixS matHom u) = 11) ∧
    (orderOf u = 31 → Module.finrank (ZMod 5) (fixS matHom u) = 3) ∧
    (orderOf u = 37 → Module.finrank (ZMod 5) (fixS matHom u) = 3) ∧
    (orderOf u = 67 → Module.finrank (ZMod 5) (fixS matHom u) = 1) :=
  ⟨dim_of_order (by norm_num) (by decide +kernel) order7 dim7,
    dim_of_order (by norm_num) (by decide +kernel) order11 dim11,
    dim_of_order (by norm_num) (by decide +kernel) order31 dim31,
    dim_of_order (by norm_num) (by decide +kernel) order37 dim37,
    dim_of_order (by norm_num) (by decide +kernel) order67 dim67⟩

theorem excl {u z : J} {q d dz : ℕ} (hq : q.Prime) (hz : orderOf z = q)
    (hdu : Module.finrank (ZMod 5) (fixS matHom u) = d)
    (hdz : Module.finrank (ZMod 5) (fixS matHom z) = dz)
    (h : ∀ f, f ≤ dz → ¬ 5 ^ d ≡ 5 ^ f [MOD q]) : ¬ Commute u z := by
  haveI : Fact q.Prime := ⟨hq⟩
  refine not_commute_of_count matHom (hz ▸ pow_orderOf_eq_one z) ?_
  intro f hf1 _ hf3
  rw [ZMod.card, hdu] at hf3
  rw [hdz] at hf1
  exact h f hf1 hf3

theorem ly_big_centralizers_J
    (h3 : ∀ u z : J, (orderOf z = 31 ∨ orderOf z = 37 ∨ orderOf z = 67) → orderOf u = 3 →
      ¬ Commute u z) :
    ∀ u : J, (orderOf u = 31 ∨ orderOf u = 37 ∨ orderOf u = 67) →
      Nat.card (centralizer ({u} : Set J)) = orderOf u := by
  refine ly_big_centralizers hG ?_ ?_ ?_
  · intro u z hz hu hc
    have hbig : ∀ n : ℕ, Nat.Coprime (31 * 37 * 67) n → ¬ orderOf z ∣ n := by
      intro n hn hd
      have hp : orderOf z ∣ 31 * 37 * 67 := by
        rcases hz with e | e | e <;> rw [e] <;> norm_num
      have h1 := Nat.dvd_gcd hp hd
      rw [hn.gcd_eq_one, Nat.dvd_one] at h1
      rcases hz with e | e | e <;> omega
    have hdz := orderOf_dvd_card_centralizer_of_commute hc
    rcases hu with e | e | e
    · obtain ⟨x, hx⟩ := involution_centralizer_fusion_generator.2 u e
      rw [← hx, card_centralizer_conj, full_involution_centralizer.2] at hdz
      exact hbig _ (by norm_num) hdz
    · exact h3 u z hz e hc
    · rcases CFSG.RankThree.PartOne.LyFive.lyFive_card_centralizer e with h | h <;>
        rw [h] at hdz <;> exact hbig _ (by norm_num) hdz
  · intro u z hz hu
    have dz := (fixdim z).2.2.2.2 hz
    rcases hu with e | e | e | e
    · exact excl (by norm_num) hz ((fixdim u).1 e) dz (fun f hf => by
        interval_cases f <;> decide)
    · exact excl (by norm_num) hz ((fixdim u).2.1 e) dz (fun f hf => by
        interval_cases f <;> decide)
    · exact excl (by norm_num) hz ((fixdim u).2.2.1 e) dz (fun f hf => by
        interval_cases f <;> decide)
    · exact excl (by norm_num) hz ((fixdim u).2.2.2.1 e) dz (fun f hf => by
        interval_cases f <;> decide)
  · intro u z hz hu
    exact excl (by norm_num) hz ((fixdim u).2.1 hu) ((fixdim z).2.2.2.1 hz) (fun f hf => by
      interval_cases f <;> decide)

end CFSG.LeanEval.Ore.Cyclic.LyModel
