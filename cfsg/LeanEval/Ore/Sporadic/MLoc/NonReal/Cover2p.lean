module

public import LeanEval.Ore.Sporadic.Local.Sylow
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group

/-!
# Cover for elements of order `2p` whose `p`-th power is a fixed involution `s`

`g^p = s`, `g` of order `2p`, `p` odd with `p ∥ |C(s)|`: then `g` is `C(s)`-conjugate to `s * y^k`
for any fixed `y ∈ C(s)` of order `p` (Sylow in `C(s)`).  No centraliser bound is needed.
-/

public section

namespace CFSG.LeanEval.Ore.M.NonReal

variable {G : Type*} [Group G]

theorem orderOf_pow_succ_eq {g : G} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : orderOf g = 2 * p) : orderOf (g ^ (p + 1)) = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  obtain ⟨k, hk⟩ := hodd
  have h1 : (g ^ (p + 1)) ^ p = 1 := by
    rw [← pow_mul, show (p + 1) * p = 2 * p * (k + 1) by rw [hk]; ring, pow_mul, ← hg,
      pow_orderOf_eq_one, one_pow]
  have h2 : g ^ (p + 1) ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hg] at this
    have := Nat.le_of_dvd (by omega) this
    have := hp.two_le
    omega
  exact orderOf_eq_prime h1 h2

theorem cover_two_mul_prime [Finite G] {s : G} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hnd : ¬ p ^ 2 ∣ Nat.card (Subgroup.centralizer ({s} : Set G))) {y g : G}
    (hy : orderOf y = p) (hyc : y ∈ Subgroup.centralizer ({s} : Set G)) (hg : orderOf g = 2 * p)
    (hgs : g ^ p = s) :
    ∃ d ∈ Subgroup.centralizer ({s} : Set G), ∃ k : ℕ, d * g * d⁻¹ = s * y ^ k := by
  set C := Subgroup.centralizer ({s} : Set G) with hC
  have hgc : g ∈ C := by
    rw [hC, Subgroup.mem_centralizer_singleton_iff, ← hgs]
    exact ((Commute.refl g).pow_right p).eq
  set y' := g ^ (p + 1) with hy'
  have hy'o : orderOf y' = p := orderOf_pow_succ_eq hp hp2 hg
  have hy'c : y' ∈ C := Subgroup.pow_mem C hgc _
  have hdvd : p ∣ Nat.card C := by
    rw [← hy]; exact Subgroup.orderOf_dvd_natCard C hyc
  have hyC : orderOf (⟨y, hyc⟩ : C) = p := by rw [Subgroup.orderOf_mk]; exact hy
  have hy'C : orderOf (⟨y', hy'c⟩ : C) = p := by rw [Subgroup.orderOf_mk]; exact hy'o
  obtain ⟨d, k, -, -, hd⟩ := exists_conj_eq_pow hp hdvd hnd hyC hy'C
  refine ⟨d, d.2, k, ?_⟩
  have hd' : (d : G) * y' * (d : G)⁻¹ = y ^ k := by simpa using congrArg Subtype.val hd
  have hdcs : (d : G) * s * (d : G)⁻¹ = s := by
    have := Subgroup.mem_centralizer_singleton_iff.1 d.2
    exact mul_inv_eq_iff_eq_mul.2 this
  have hgdec : g = y' * s := by
    have h2 : g ^ (2 * p) = 1 := hg ▸ pow_orderOf_eq_one g
    rw [hy', ← hgs, ← pow_add, show p + 1 + p = 2 * p + 1 by ring, pow_succ, h2, one_mul]
  calc (d : G) * g * (d : G)⁻¹ = ((d : G) * y' * (d : G)⁻¹) * ((d : G) * s * (d : G)⁻¹) := by
        rw [hgdec]; group
    _ = y ^ k * s := by rw [hd', hdcs]
    _ = s * y ^ k := by
        have : s * y = y * s := (Subgroup.mem_centralizer_singleton_iff.1 hyc).symm
        exact ((Commute.pow_left (show Commute y s from this.symm) k).eq)

/-- exponent bookkeeping: `s * y ^ k0` with `k0` prime to `p` is `(s*y)^k` for some `k` prime to `2p` -/
theorem exists_pow_eq_mul_pow {s y : G} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hs : orderOf s = 2) (hy : orderOf y = p) (hsy : s * y = y * s) {k0 : ℕ}
    (hk0 : ¬ p ∣ k0) : ∃ k : ℕ, k.Coprime (2 * p) ∧ (s * y) ^ k = s * y ^ k0 := by
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  set r := k0 % p with hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => hk0 (Nat.dvd_of_mod_eq_zero h))
  have hrlt : r < p := Nat.mod_lt _ hp.pos
  have hyr : y ^ k0 = y ^ r := by rw [hr, ← hy, pow_mod_orderOf]
  have hs2 : s ^ 2 = 1 := by rw [← hs]; exact pow_orderOf_eq_one s
  obtain ⟨k, hkodd, hkp⟩ : ∃ k : ℕ, k % 2 = 1 ∧ k % p = r := by
    rcases Nat.even_or_odd r with he | ho
    · refine ⟨r + p, ?_, ?_⟩
      · have := hodd; rcases he with ⟨t, ht⟩; rcases hodd with ⟨u, hu⟩; omega
      · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hrlt]
    · refine ⟨r, ?_, Nat.mod_eq_of_lt hrlt⟩
      rcases ho with ⟨t, ht⟩; omega
  refine ⟨k, ?_, ?_⟩
  · have h2 : Nat.Coprime k 2 := by
      rw [Nat.coprime_comm]; exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
    have h3 : Nat.Coprime k p := by
      rw [Nat.coprime_comm]
      refine (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => ?_)
      have := Nat.mod_eq_zero_of_dvd h
      omega
    exact Nat.Coprime.mul_right h2 h3
  · have hc : Commute s y := hsy
    rw [hc.mul_pow]
    have e1 : s ^ k = s := by
      have : k = 2 * (k / 2) + 1 := by omega
      rw [this, pow_succ, pow_mul, hs2, one_pow, one_mul]
    have e2 : y ^ k = y ^ k0 := by
      rw [hyr, ← hkp]
      have := pow_mod_orderOf y k
      rw [hy] at this
      exact this.symm
    rw [e1, e2]

theorem cover_two_p [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpG : ¬ p ^ 2 ∣ Nat.card G) {s y : G} (hs : orderOf s = 2) (hy : orderOf y = p)
    (hsy : s * y = y * s) {g : G} (hg : orderOf g = 2 * p) (hgs : g ^ p = s) :
    ∃ k : ℕ, k.Coprime (2 * p) ∧ IsConj ((s * y) ^ k) g := by
  have hyc : y ∈ Subgroup.centralizer ({s} : Set G) :=
    Subgroup.mem_centralizer_singleton_iff.2 hsy.symm
  have hnd : ¬ p ^ 2 ∣ Nat.card (Subgroup.centralizer ({s} : Set G)) := fun h =>
    hpG (h.trans (Subgroup.card_subgroup_dvd_card _))
  obtain ⟨d, -, k0, hd⟩ := cover_two_mul_prime hp hp2 hnd hy hyc hg hgs
  have hk0 : ¬ p ∣ k0 := by
    intro h
    have : y ^ k0 = 1 := orderOf_dvd_iff_pow_eq_one.1 (hy ▸ h)
    rw [this, mul_one] at hd
    have h2 : orderOf (d * g * d⁻¹) = 2 * p := by
      rw [← hg]; exact orderOf_injective (MulAut.conj d).toMonoidHom (MulAut.conj d).injective g
    rw [hd, hs] at h2
    have := hp.two_le
    omega
  obtain ⟨k, hk, hke⟩ := exists_pow_eq_mul_pow hp hp2 hs hy hsy hk0
  refine ⟨k, hk, isConj_iff.2 ⟨d⁻¹, ?_⟩⟩
  rw [hke, ← hd]; group

end CFSG.LeanEval.Ore.M.NonReal
