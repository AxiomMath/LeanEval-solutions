module

public import LeanEval.Ore.Sporadic.M3B.P16.HNK
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Facts2

/-!
# `Gmat`: an element of order 5 commutes with no element of order 13, 23, 29

* 5A (`InvertedByTwoA`): unconditional.  `K = C(α) ∩ C(a) ≃* HN` sits in `C(a)` and
  `|C(a)| ≤ 5|HN|` (`centFiveA_Gmat`), so a prime `q ≥ 7` dividing `|C(a)|` divides `|HN|`.
* 5B (not inverted): from the named hypothesis `Cent5BDvd` (`|C(z)| ∣ 5^7·1209600`), to be supplied
  from `C5B_master` (`|C(xFiveB)| = 5^7·1209600`) and the 5-census.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated CFSG.Open CFSG.Blueprint
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- every non-5A element of order 5 has centraliser order dividing `5^7·1209600` -/
@[expose] def Cent5BDvd : Prop :=
  ∀ z : Gmat, orderOf z = 5 → ¬ InvertedByTwoA z →
    Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat)) ∣ 5 ^ 7 * 1209600

/-- a prime `q ≥ 7` dividing `|C(a)|` for a 5A element `a` divides `|HN|` -/
theorem prime_dvd_card_HN_of_cent5A {a : Gmat} (ha : orderOf a = 5) (hI : InvertedByTwoA a)
    {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q)
    (hd : q ∣ Nat.card ↥(Subgroup.centralizer ({a} : Set Gmat))) :
    q ∣ 273030912000000 := by
  obtain ⟨α, hα2, hαc, hinv⟩ := hI
  obtain ⟨e⟩ := M3B.P16.hn_iso_Gmat ha hα2 hαc hinv
  set K : Subgroup Gmat :=
    Subgroup.centralizer ({α} : Set Gmat) ⊓ Subgroup.centralizer ({a} : Set Gmat) with hK
  have hKcard : Nat.card ↥K = 273030912000000 := by
    rw [Nat.card_congr e.toEquiv]; exact CFSG.Sporadic.HN.card_HN
  have hKle : K ≤ Subgroup.centralizer ({a} : Set Gmat) := inf_le_right
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hKle
  have hle := M3B.P16.centFiveA_Gmat a ha ⟨α, hα2, hαc, hinv⟩
  rw [hm, hKcard] at hle hd
  have hm5 : m ≤ 5 := by omega
  rcases (Nat.Prime.dvd_mul hq).1 hd with h | h
  · exact h
  · have := Nat.le_of_dvd (by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hm
        exact absurd hm (by
          have := Nat.card_pos (α := ↥(Subgroup.centralizer ({a} : Set Gmat)))
          omega)
      · exact h0) h
    omega

theorem not_commute_five_A {a y : Gmat} {q : ℕ} (ha : orderOf a = 5) (hI : InvertedByTwoA a)
    (hq : q.Prime) (hq7 : 7 ≤ q) (hy : orderOf y = q)
    (hnd : ¬ q ∣ 273030912000000) : a * y ≠ y * a := by
  intro hc
  have hd := orderOf_dvd_card_cent hc
  rw [hy] at hd
  exact hnd (prime_dvd_card_HN_of_cent5A ha hI hq hq7 hd)

theorem not_commute_five_B (h : Cent5BDvd) {z y : Gmat} {q : ℕ} (hz : orderOf z = 5)
    (hI : ¬ InvertedByTwoA z) (hy : orderOf y = q) (hnd : ¬ q ∣ 5 ^ 7 * 1209600) :
    z * y ≠ y * z := by
  intro hc
  have hd := orderOf_dvd_card_cent hc
  rw [hy] at hd
  exact hnd (hd.trans (h z hz hI))

/-- F5: for `q ∈ {13, 23, 29}`, no element of order 5 commutes with an element of order `q` -/
theorem not_commute_five (h : Cent5BDvd) {z y : Gmat} {q : ℕ} (hq : q = 13 ∨ q = 23 ∨ q = 29)
    (hz : orderOf z = 5) (hy : orderOf y = q) : z * y ≠ y * z := by
  have hp : q.Prime ∧ 7 ≤ q ∧ ¬ q ∣ 273030912000000 ∧ ¬ q ∣ 5 ^ 7 * 1209600 := by
    rcases hq with rfl | rfl | rfl <;> refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  by_cases hI : InvertedByTwoA z
  · exact not_commute_five_A hz hI hp.1 hp.2.1 hy hp.2.2.1
  · exact not_commute_five_B h hz hI hy hp.2.2.2

/-- F5 for `q = 17`: no element of order 5 commutes with an element of order 17 -/
theorem not_commute_five_17 (h : Cent5BDvd) {z y : Gmat} (hz : orderOf z = 5)
    (hy : orderOf y = 17) : z * y ≠ y * z := by
  have hp : ¬ 17 ∣ 273030912000000 ∧ ¬ 17 ∣ 5 ^ 7 * 1209600 := by norm_num
  by_cases hI : InvertedByTwoA z
  · exact not_commute_five_A (q := 17) hz hI (by norm_num) (by norm_num) hy hp.1
  · exact not_commute_five_B h hz hI hy hp.2

end CFSG.LeanEval.Ore.M.BigPair
