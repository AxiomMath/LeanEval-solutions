module

public import LeanEval.Ore.Sporadic.B.Primes.Generic
public import LeanEval.Ore.Sporadic.B.Primes.Invol
public import LeanEval.Ore.Sporadic.B.Primes.P1323
public import LeanEval.Ore.Sporadic.B.Slp13.Fact
public import LeanEval.Ore.Sporadic.B.Slp17.Fact
public import LeanEval.Ore.Sporadic.B.Slp19.Fact
public import LeanEval.Ore.Sporadic.B.Slp23.Fact

/-!
# `B`: centralisers of all elements of order 13, 17, 19, 23

`p ∥ |B|` makes every order-`p` element conjugate to a power of a fixed `t`, and `C(t ^ k) ≤ C(t)`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic Subgroup

/-- Sylow reduction: if `p ∥ |G|`, `t` has order `p` and `|C(t)| ≤ N`, then `|C(s)| ≤ N` for
every `s` of order `p`. -/
theorem card_centralizer_le_of_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card G) (hnd : ¬ p ^ 2 ∣ Nat.card G) {t : G} (ht : orderOf t = p) {N : ℕ}
    (hC : Nat.card (centralizer ({t} : Set G)) ≤ N) {s : G} (hs : orderOf s = p) :
    Nat.card (centralizer ({s} : Set G)) ≤ N := by
  obtain ⟨x, k, hk0, hkp, hx⟩ := exists_conj_eq_pow hp hdvd hnd ht hs
  have hconj : IsConj s (t ^ k) := isConj_iff.2 ⟨x, hx⟩
  rw [CFSG.Monster.Existence.natCard_centralizer_eq_of_isConj hconj]
  refine le_trans (Subgroup.card_le_of_le ?_) hC
  have hcop : Nat.Coprime k p := (Nat.coprime_comm.1
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hk0 hkp)))
  obtain ⟨k', -, hk'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  have htk : t = (t ^ k) ^ k' := by
    rw [← pow_mul, ← pow_mod_orderOf, ht]
    have : k * k' % p = 1 := hk'
    rw [this]; simp
  intro g hg
  rw [mem_centralizer_iff] at hg ⊢
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  rw [hh]
  have hc : Commute ((t ^ k) ^ k') g := Commute.pow_left (hg _ rfl) k'
  rw [← htk] at hc
  exact hc.eq

/-- Every element of order 13 in `B` has centraliser of order `≤ 312`. -/
theorem B13_card_centralizer_le_all : ∀ s : B, orderOf s = 13 → Nat.card (centralizer ({s} : Set B)) ≤ 312 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨ht, hx, -⟩ := Slp13.B13_data
  exact fun s hs => card_centralizer_le_of_sylow (p := 13) (by norm_num)
    (by rw [card_B]; decide +kernel) (by rw [card_B]; decide +kernel) ht
    (B13_card_centralizer_le _ _ ht hx) hs

/-- Every element of order 17 in `B` has centraliser of order `≤ 68`. -/
theorem B17_card_centralizer_le_all : ∀ s : B, orderOf s = 17 → Nat.card (centralizer ({s} : Set B)) ≤ 68 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨ht, hx, -⟩ := Slp17.B17_data
  exact fun s hs => card_centralizer_le_of_sylow (p := 17) (by norm_num)
    (by rw [card_B]; decide +kernel) (by rw [card_B]; decide +kernel) ht
    (B17_card_centralizer_le _ _ ht hx) hs

/-- Every element of order 19 in `B` has centraliser of order `≤ 38`. -/
theorem B19_card_centralizer_le_all : ∀ s : B, orderOf s = 19 → Nat.card (centralizer ({s} : Set B)) ≤ 38 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨t, x, w, ht, hx, -⟩ := Slp19.B19_dataW_ok
  exact fun s hs => card_centralizer_le_of_sylow (p := 19) (by norm_num)
    (by rw [card_B]; decide +kernel) (by rw [card_B]; decide +kernel) ht
    (B19_card_centralizer_le _ _ ht hx) hs

/-- Every element of order 23 in `B` has centraliser of order `≤ 46`. -/
theorem B23_card_centralizer_le_all : ∀ s : B, orderOf s = 23 → Nat.card (centralizer ({s} : Set B)) ≤ 46 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨t, x, z, ht, hx, -⟩ := Slp23.B23_data_ok
  exact fun s hs => card_centralizer_le_of_sylow (p := 23) (by norm_num)
    (by rw [card_B]; decide +kernel) (by rw [card_B]; decide +kernel) ht
    (B23_card_centralizer_le _ _ ht hx) hs

end CFSG.LeanEval.Ore
