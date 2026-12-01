module

public import LeanEval.FiveTransitive.LieDPhi

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Open BV CFSG.LieType.Universal.Spin

theorem two_ne_zero_of_card' {K : Type} [Field K] [Finite K] {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    (hK : Nat.card K = p ^ f) (hp2 : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  letI : Fintype K := Fintype.ofFinite K
  have hc : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h
  obtain ⟨m, hm⟩ := FiniteField.card K 2
  rw [Nat.card_eq_fintype_card] at hK
  have hdvd : p ∣ 2 ^ (m : ℕ) := by
    have : p ∣ p ^ f := dvd_pow_self p (by omega)
    rw [← hK, hm.2] at this
    exact this
  have : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)

theorem card_WD {K : Type} [Field K] [Finite K] (m : ℕ) :
    Nat.card (WD K (m + 1)) = Nat.card K ^ (2 * m + 4) := by
  letI : Fintype K := Fintype.ofFinite K
  rw [Nat.card_prod, Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  rw [show 2 * m + 4 = (m + 1 + (m + 1 + 1)) + 1 by omega, pow_succ]

/-- **(b) for `PΩ⁺(2r, Q)`, `Q` odd, `r = m+4`:** every proper subgroup has index at least `(Q+1)·Q^(2r-4)`.
Proved by the Heisenberg orbit bound for the unipotent radical of a totally singular line stabiliser. -/
theorem index_pOmegaPlus_odd {G : Type} [Group G] [Finite G] {m p f : ℕ}
    (hG : StatedClassicalModel G .POmegaPlus (m + 4) p f) (hp2 : p ≠ 2) (H : Subgroup G)
    (hH : H ≠ ⊤) : (p ^ f + 1) * (p ^ f) ^ (2 * m + 4) ≤ H.index := by
  classical
  have hsimple : IsSimpleGroup G := CFSG.Open.StatedAPI.isSimpleGroup_of_statedClassicalModel hG
  obtain ⟨hadm, K, _, hfin, hK, ⟨e⟩⟩ := hG
  have hp := hadm.1
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_card' hp hadm.2.1 hK hp2
  letI : Fintype K := Fintype.ofFinite K
  have hodd : Odd (Nat.card K) := by rw [hK]; exact (hp.odd_of_ne_two hp2).pow
  have ha : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hq2 : 2 ≤ Nat.card K := by
    have := Finite.one_lt_card (α := K); omega
  have hW : Nat.card K ≤ Nat.card (WD K (m + 1)) := by
    rw [card_WD]
    calc Nat.card K = Nat.card K ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have key := index_lower_of_phi hsimple hodd h2 (quadPlus (m + 4) K) (StatedQuadPlus (m + 4) K)
    (coe_quadPlus (m + 4) K) e (quadD (-1 : K) (m + 1)) (odd_hnd' h2 ha) (leviD h2 ha m)
    (PhiPlus h2) (quadPlus_PhiPlus h2) hW H hH
  rw [card_WD, hK] at key
  exact key

end CFSG.Applications.LeanEval.FiveTransitive
