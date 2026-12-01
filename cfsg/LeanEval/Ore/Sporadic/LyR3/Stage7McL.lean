module

public import LeanEval.Ore.Sporadic.McL.Export
public import LeanEval.Ore.Sporadic.LyR3.Stage7Cyc
public import CFSG.Sporadic.McL

/-!
# McL facts for stage 7, from the exported class data `McL_classExport`

* every element of order 7 of McL has centraliser of order 14 (classes 7A, 7B, reps 15, 16);
* `|McL| = 2^7 · 7016625`.
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.LeanEval.Ore.McLS Subgroup

theorem card_cent_conj {G : Type*} [Group G] (c a : G) :
    Nat.card (centralizer ({c * a * c⁻¹} : Set G)) = Nat.card (centralizer ({a} : Set G)) := by
  have := card_centralizer_equiv' (MulAut.conj c) a
  rw [MulAut.conj_apply] at this
  exact this.symm

theorem mcl_no3 : ∀ q : CFSG.Blueprint.NativeSporadic.McL, orderOf q = 7 →
    ¬ 3 ∣ Nat.card (centralizer ({q} : Set CFSG.Blueprint.NativeSporadic.McL)) := by
  have hE : ClassExport CFSG.Blueprint.NativeSporadic.McL := McL_classExport
  obtain ⟨rep, h1, h2, h3, h4, h5, h6⟩ := hE
  intro q hq
  rcases h5 q with rfl | ⟨k, hk⟩
  · rw [orderOf_one] at hq; omega
  · obtain ⟨c, hc⟩ := isConj_iff.1 hk
    have hqo : orderOf q = mclOrd k := by rw [← hc, orderOf_conj_eq_s7, h2]
    have hcard : Nat.card (centralizer ({q} : Set CFSG.Blueprint.NativeSporadic.McL)) = mclCent k := by
      rw [← h3 k, ← hc]
      exact card_cent_conj c (rep k)
    rw [hcard]
    have hk7 : mclOrd k = 7 := hqo ▸ hq
    have : mclCent k = 14 := by
      revert hk7; fin_cases k <;> decide
    omega

theorem mcl_no3_11 : ∀ q : CFSG.Blueprint.NativeSporadic.McL, orderOf q = 11 →
    ¬ 3 ∣ Nat.card (centralizer ({q} : Set CFSG.Blueprint.NativeSporadic.McL)) := by
  have hE : ClassExport CFSG.Blueprint.NativeSporadic.McL := McL_classExport
  obtain ⟨rep, h1, h2, h3, h4, h5, h6⟩ := hE
  intro q hq
  rcases h5 q with rfl | ⟨k, hk⟩
  · rw [orderOf_one] at hq; omega
  · obtain ⟨c, hc⟩ := isConj_iff.1 hk
    have hqo : orderOf q = mclOrd k := by rw [← hc, orderOf_conj_eq_s7, h2]
    have hcard : Nat.card (centralizer ({q} : Set CFSG.Blueprint.NativeSporadic.McL)) = mclCent k := by
      rw [← h3 k, ← hc]
      exact card_cent_conj c (rep k)
    rw [hcard]
    have hk7 : mclOrd k = 11 := hqo ▸ hq
    have : mclCent k = 11 := by
      revert hk7; fin_cases k <;> decide
    omega

theorem no3_of_equiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) {p : ℕ}
    (hB : ∀ q : B, orderOf q = p → ¬ 3 ∣ Nat.card (centralizer ({q} : Set B))) :
    ∀ q : A, orderOf q = p → ¬ 3 ∣ Nat.card (centralizer ({q} : Set A)) := by
  intro q hq
  rw [card_centralizer_equiv' e q]
  exact hB (e q) (by rw [MulEquiv.orderOf_eq]; exact hq)

end CFSG.LeanEval.Ore.LyR3
