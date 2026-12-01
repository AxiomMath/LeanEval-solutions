module

public import LeanEval.Ore.Sporadic.MLoc.BigPair.PairKit

/-!
# Pair lemmas with divisibility-form words

`HasNormWordDvd G p m`: a word for `p` whose multiplier order is a positive multiple of `m`.
-/

public section

namespace CFSG.LeanEval.Ore.M.BigPair

variable {G : Type*} [Group G] [Finite G]

@[expose] def HasNormWordDvd (G : Type*) [Group G] (p m : ℕ) : Prop :=
  ∃ n, 0 < n ∧ m ∣ n ∧ HasNormWord G p n

theorem HasNormWord.toDvd {p n : ℕ} (h : HasNormWord G p n) (hn : 0 < n) :
    HasNormWordDvd G p n := ⟨n, hn, dvd_rfl, h⟩

theorem padic_mono {r m n : ℕ} (hr : r.Prime) (hn : 0 < n) (h : m ∣ n) :
    padicValNat r m ≤ padicValNat r n := by
  haveI := Fact.mk hr
  have hm : m ≠ 0 := by rintro rfl; simp at h; omega
  rw [← padicValNat_dvd_iff_le hn.ne']
  exact (pow_padicValNat_dvd (p := r) (n := m)).trans h

theorem pair_prime' {p q m r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hw : HasNormWordDvd G p m) (hpnd : ¬ p ^ 2 ∣ Nat.card G) (hqnd : ¬ q ^ 2 ∣ Nat.card G)
    (hv : padicValNat r (q - 1) < padicValNat r m) (hF : NoOrderCommute G r q) {g : G}
    (hpg : p ∣ orderOf g) (hqg : q ∣ orderOf g) : False := by
  obtain ⟨n, hn, hmn, hw⟩ := hw
  exact pair_prime hp hq hr hw hpnd hqnd (hv.trans_le (padic_mono hr hn hmn)) hF hpg hqg

theorem pair_chain' {p q m r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hw : HasNormWordDvd G p m) (hpnd : ¬ p ^ 2 ∣ Nat.card G) (hqnd : ¬ q ^ 2 ∣ Nat.card G)
    (hv : padicValNat r (q - 1) < padicValNat r m) (hrq : r.Coprime q)
    (hpair : ∀ g : G, r ∣ orderOf g → q ∣ orderOf g → False) {g : G}
    (hpg : p ∣ orderOf g) (hqg : q ∣ orderOf g) : False := by
  obtain ⟨n, hn, hmn, hw⟩ := hw
  exact pair_chain hp hq hr hw hpnd hqnd (hv.trans_le (padic_mono hr hn hmn)) hrq hpair hpg hqg

/-- the orbit route: `13`-side pair, via `Orbit13` -/
theorem orbit_route {p q m r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hw : HasNormWordDvd G p m) (hrm : r ∣ m) (hpnd : ¬ p ^ 2 ∣ Nat.card G)
    (hq4 : ¬ q ^ 4 ∣ Nat.card G) (hmod : ∀ d, 1 ≤ d → d < 4 → ¬ q ^ d ≡ 1 [MOD r]) {g : G}
    (hpg : p ∣ orderOf g) (hqg : q ∣ orderOf g) :
    ∃ u v : G, orderOf u = r ∧ orderOf v = q ∧ Commute u v := by
  obtain ⟨n, hn, hmn, hw⟩ := hw
  obtain ⟨y, z, hy, hz, hyz⟩ := exists_yz hpg hqg
  obtain ⟨g', k, hg, hk⟩ := word_transfer hp hw hpnd hy
  exact exists_orders_commute_orbit hq hr hy hq4 hmod hz hyz.symm hg (by rw [hk]; exact hrm.trans hmn)

end CFSG.LeanEval.Ore.M.BigPair
