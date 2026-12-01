module

public import LeanEval.Ore.Sporadic.B.Primes.Open

/-!
# `31 ∤ |C_B(u)|` for `u` of order 3 and 5

The `31` versions of `B_three_not_dvd_47` (3A: `387370509926400`, 3B: `65303470080`) and of
`B_open_five_not_dvd_47` (5A by Lagrange with `HS ≤ C(sFiveA)`; 5B is the named hypothesis
`h5B : 31 ∤ |C(zFive)|`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Dickson.I271
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Monster.B.Pinned

/-- `31` does not divide the centraliser order of any element of order 3 in `B`. -/
theorem B_three_not_dvd_31 (tB : B) (htB : orderOf tB = 3)
    (hcard : Nat.card (Subgroup.centralizer ({tB} : Set B)) = 65303470080)
    (u : B) (hu : orderOf u = 3) : ¬ 31 ∣ Nat.card (Subgroup.centralizer ({u} : Set B)) := by
  by_cases hA : BD.B3B.InvA' u
  · rw [CFSG.HardMathSupport.Dickson.I271.card_centralizer_of_invA u hu hA]
    norm_num
  · have hconj := BD.B3B.hlink_B tB htB hcard u hu hA
    obtain ⟨c, hc⟩ := isConj_iff.1 hconj
    have h : Nat.card (Subgroup.centralizer ({u} : Set B)) =
        Nat.card (Subgroup.centralizer ({tB} : Set B)) := by
      have := natCard_centralizer_mulEquiv (MulAut.conj c) tB
      simpa [MulAut.conj_apply, hc] using this
    rw [h, hcard]
    norm_num

/-- `31 ∤ |C_B(sFiveA)|`, by Lagrange with `HS ≤ C(sFiveA)`. -/
theorem not_dvd_31_card_centralizer_sFiveA :
    ¬ 31 ∣ Nat.card (Subgroup.centralizer ({sFiveA} : Set B)) := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨E, hE, ⟨e⟩⟩ := tabBFiveAHS_of_cert
  have hcard : Nat.card E = 44352000 := by
    rw [Nat.card_congr e.toEquiv]; exact CFSG.Sporadic.HS.card_HS
  exact not_dvd_card_of_subgroup hE (p := 31) (N := 665280000) (by norm_num)
    (by rw [hcard]; norm_num) TabBFiveCent.tabBFiveACard_holds (by rw [hcard]; norm_num)

/-- `31` does not divide the centraliser order of any element of order 5 in `B`, given the 5B
hypothesis `h5B`. -/
theorem B_five_not_dvd_31 (h5B : ¬ 31 ∣ Nat.card (Subgroup.centralizer ({zFive} : Set B)))
    (u : B) (hu : orderOf u = 5) : ¬ 31 ∣ Nat.card (Subgroup.centralizer ({u} : Set B)) := by
  obtain ⟨t, ht, hc⟩ := BD.hT_5 u hu
  rw [← CFSG.Monster.Existence.natCard_centralizer_eq_of_isConj hc]
  simp only [BD.T5, Set.mem_setOf_eq] at ht
  obtain ⟨c, hc5, rfl | rfl⟩ := ht
  · rw [centralizer_pow_five_eq' orderOf_zFive hc5]; exact h5B
  · rw [centralizer_pow_five_eq' orderOf_sFiveA hc5]; exact not_dvd_31_card_centralizer_sFiveA

end CFSG.LeanEval.Ore
