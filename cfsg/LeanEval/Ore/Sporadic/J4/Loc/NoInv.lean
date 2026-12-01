module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.A5.Kc3J4Dec2B1ZK
public import CFSG.Sporadic.J4.QT2LocCntMain
public import CFSG.Sporadic.J4.QTRankInvProof
public import CFSG.Sporadic.J4.Local

/-!
# No involution commutes with an element whose order is coprime to `|C(2A)|·|C(2B)|`

(Copy of the corpus lemma `SimsSporJ4Cent.no_inv_commute`, with a smaller import closure.)
-/

public section

namespace CFSG.LeanEval.Ore.J4Loc

open CFSG.Sporadic.J4

theorem card_centralizer_eq_of_isConj' {G : Type*} [Group G] [Finite G] {x y : G} (h : IsConj x y) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card (Subgroup.centralizer ({y} : Set G)) := by
  have hx := Subgroup.card_mul_index (Subgroup.centralizer ({x} : Set G))
  have hy := Subgroup.card_mul_index (Subgroup.centralizer ({y} : Set G))
  rw [Subgroup.index_centralizer_eq_ncard, h.conjugatesOf_eq,
    ← Subgroup.index_centralizer_eq_ncard] at hx
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (hx.trans hy.symm)

theorem no_inv_commute'
    (hF : J4Facts) {z : CFSG.Sporadic.J4.J} {p : ℕ} (hz : orderOf z = p)
    (h1 : ¬ p ∣ 1816657920) (h3 : ¬ p ∣ 21799895040) :
    ∀ t : CFSG.Sporadic.J4.J, orderOf t = 2 → t * z ≠ z * t := by
  intro t ht htz
  have hsq : t * t = 1 := by
    have h := pow_orderOf_eq_one t
    rw [ht, sq] at h
    exact h
  have hne : t ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at ht
    norm_num at ht
  have hzC : z ∈ Subgroup.centralizer ({t} : Set CFSG.Sporadic.J4.J) := by
    have h := (Subgroup.mem_centralizer_singleton_iff (g := t) (k := z)).mpr htz.symm
    exact h
  have hdvd : p ∣ Nat.card (Subgroup.centralizer ({t} : Set CFSG.Sporadic.J4.J)) := by
    have h := Subgroup.orderOf_dvd_natCard _ hzC
    rw [hz] at h
    exact h
  rcases QT.inv_conj_root hF hsq hne with h | h
  · rw [← card_centralizer_eq_of_isConj' h, CFSG.QuasithinUnique.A5.card_centralizer_eta_one] at hdvd
    exact h1 hdvd
  · rw [← card_centralizer_eq_of_isConj' h, QT2.card_centralizer_eta_three] at hdvd
    exact h3 hdvd

end CFSG.LeanEval.Ore.J4Loc
