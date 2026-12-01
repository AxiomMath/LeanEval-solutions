module

public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFiveCentA
public import CFSG.Sporadic.HS
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterTwoA

/-!
# `47 ∤ |C_B(u)|` for `u` in the class 5A

Lagrange with a lower-bound subgroup: `HS ≤ C(sFiveA)` (`tabBFiveAHS_of_cert`) and
`|C(sFiveA)| < 665280000 < 47 |HS|` give `47 ∤ |C(sFiveA)|`, hence the same for every conjugate.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- Lagrange test: `K ≤ C`, `p ∤ |K|`, `|C| < N ≤ p |K|` give `p ∤ |C|`. -/
theorem not_dvd_card_of_subgroup {G : Type*} [Group G] [Finite G] {K C : Subgroup G}
    (hKC : K ≤ C) {p N : ℕ} (hp : p.Prime) (hK : ¬ p ∣ Nat.card K) (hC : Nat.card C < N)
    (hN : N ≤ p * Nat.card K) : ¬ p ∣ Nat.card C := by
  intro h
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hKC
  rw [hk] at h
  rcases hp.dvd_mul.1 h with h1 | h1
  · exact hK h1
  · have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, mul_zero] at hk; exact Nat.card_pos.ne' hk)
    have := Nat.le_of_dvd hk0 h1
    have h2 : p * Nat.card K ≤ Nat.card K * k := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ this
    omega

/-- `47 ∤ |C_B(sFiveA)|`. -/
theorem not_dvd_47_card_centralizer_sFiveA :
    ¬ 47 ∣ Nat.card (Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B)) := by
  haveI : Finite NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨E, hE, ⟨e⟩⟩ := tabBFiveAHS_of_cert
  have hcard : Nat.card E = 44352000 := by
    rw [Nat.card_congr e.toEquiv]; exact CFSG.Sporadic.HS.card_HS
  exact not_dvd_card_of_subgroup hE (p := 47) (N := 665280000) (by norm_num)
    (by rw [hcard]; norm_num) TabBFiveCent.tabBFiveACard_holds (by rw [hcard]; norm_num)

/-- every conjugate of `sFiveA` (the class 5A) -/
theorem not_dvd_47_card_centralizer_of_isConj_sFiveA {u : NativeSporadic.B}
    (h : IsConj sFiveA u) : ¬ 47 ∣ Nat.card (Subgroup.centralizer ({u} : Set NativeSporadic.B)) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have : Nat.card (Subgroup.centralizer ({u} : Set NativeSporadic.B)) =
      Nat.card (Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B)) := by
    have := natCard_centralizer_mulEquiv
      (MulAut.conj c) sFiveA
    simpa [MulAut.conj_apply, hc] using this
  rw [this]; exact not_dvd_47_card_centralizer_sFiveA

end CFSG.LeanEval.Ore
