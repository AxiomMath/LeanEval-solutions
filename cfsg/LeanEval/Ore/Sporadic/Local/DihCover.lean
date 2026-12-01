module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Tactic.Group
public import LeanEval.Ore.Sporadic.Local.Cover
public import LeanEval.Ore.Sporadic.Local.Sylow

public section

/-! Dihedral trick: if `b` inverts `g` and `c` conjugates `b` to `g * b`, every odd power of `g`
is a commutator. Combined with Sylow-`p` of the centraliser of `g ^ p` this covers all elements
of order `2p` whose `p`-th power is conjugate to `g ^ p`. -/

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

theorem conj_zpow_inv {g b : G} (hinv : b * g * b⁻¹ = g⁻¹) (k : ℤ) :
    b * g ^ k * b⁻¹ = g ^ (-k) := by
  rw [← conj_zpow, hinv, inv_zpow', zpow_neg]

theorem dih_odd_pow_mem (g b c : G) (hinv : b * g * b⁻¹ = g⁻¹) (hc : c * b * c⁻¹ = g * b)
    (m : ℤ) : g ^ (2 * m + 1) ∈ commutatorSet G := by
  refine mem_commutatorSet_iff.2 ⟨g ^ m * c, b, ?_⟩
  have h1 := conj_zpow_inv hinv (-m)
  rw [neg_neg] at h1
  have e : (g ^ m * c) * b * (g ^ m * c)⁻¹ * b⁻¹ = g ^ m * (c * b * c⁻¹) * g ^ (-m) * b⁻¹ := by
    group
  rw [commutatorElement_def]
  rw [e, hc]
  calc g ^ m * (g * b) * g ^ (-m) * b⁻¹ = g ^ m * g * (b * g ^ (-m) * b⁻¹) := by group
    _ = g ^ (2 * m + 1) := by rw [h1]; group

/-- Sylow cover for elements of order `2p` with `h ^ p` conjugate to `u = g ^ p`. -/
theorem mem_commutatorSet_of_dih_sylow [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (g b c : G) (hinv : b * g * b⁻¹ = g⁻¹) (hc : c * b * c⁻¹ = g * b)
    (hg2p : g ^ (2 * p) = 1) (hg2 : g ^ 2 ≠ 1)
    (hnd : ¬ p ^ 2 ∣ Nat.card (Subgroup.centralizer {g ^ p}))
    (h : G) (hh2 : h ^ 2 ≠ 1) (hhp : IsConj (h ^ p) (g ^ p)) : h ∈ commutatorSet G := by
  obtain ⟨x0, hx0⟩ := isConj_iff.1 hhp
  -- x0 * h^p * x0⁻¹ = g^p
  set u : G := g ^ p with hu
  have hpo : p % 2 = 1 := (hp.eq_two_or_odd.resolve_left hp2)
  have hu2 : u * u = 1 := by rw [hu, ← pow_add, ← two_mul]; exact hg2p
  set h' : G := x0 * h * x0⁻¹ with hh'
  have hh'p : h' ^ p = u := by rw [hh', conj_pow]; exact hx0
  suffices h' ∈ commutatorSet G from mem_commutatorSet_of_conj x0 this
  haveI : Fact p.Prime := ⟨hp⟩
  set H : Subgroup G := Subgroup.centralizer {u}
  have hcomm : ∀ k : G, k ^ p = u → k ∈ H := by
    intro k hk
    rw [Subgroup.mem_centralizer_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    rw [← hk]; exact (Commute.self_pow k p).symm.eq ▸ rfl
  have hh'H : h' ∈ H := hcomm h' hh'p
  have hgH : g ∈ H := hcomm g rfl
  have ha1 : (h' ^ 2) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hh'p, sq]; exact hu2
  have ha2 : h' ^ 2 ≠ 1 := by
    intro h0; apply hh2
    have : x0 * h ^ 2 * x0⁻¹ = 1 := by rw [← conj_pow]; exact h0
    simpa using this
  have hb1 : (g ^ 2) ^ p = 1 := by rw [← pow_mul]; exact hg2p
  let a : H := ⟨h' ^ 2, H.pow_mem hh'H 2⟩
  let a' : H := ⟨g ^ 2, H.pow_mem hgH 2⟩
  have hao : orderOf a = p := orderOf_eq_prime (Subtype.ext ha1) (fun h0 => ha2 (congrArg Subtype.val h0))
  have hbo : orderOf a' = p := orderOf_eq_prime (Subtype.ext hb1) (fun h0 => hg2 (congrArg Subtype.val h0))
  have hdvd : p ∣ Nat.card H := hao ▸ orderOf_dvd_natCard a
  obtain ⟨x, hx⟩ := exists_conj_zpowers_eq hp hdvd hnd hao hbo
  have hmem : x * a * x⁻¹ ∈ Subgroup.zpowers a' := hx ▸ Subgroup.mem_zpowers _
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hmem
  have hi' : (x : G) * h' ^ 2 * (x : G)⁻¹ = g ^ (2 * i) := by
    have := congrArg Subtype.val hi
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow] at this
    rw [zpow_mul]; simpa [a, a'] using this.symm
  have hxu : (x : G) * u = u * (x : G) := by
    have := Subgroup.mem_centralizer_iff.1 x.2 u (Set.mem_singleton u); exact this.symm
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
  set w : G := (x : G) * h' * (x : G)⁻¹ with hw
  have w2 : w ^ 2 = g ^ (2 * i) := by rw [hw, conj_pow]; exact hi'
  have wp : w ^ p = u := by
    rw [hw, conj_pow, hh'p]; rw [mul_inv_eq_iff_eq_mul]; exact hxu
  have h3 : (w ^ 2) ^ (k + 1) = u * w := by
    rw [← pow_mul, show 2 * (k + 1) = p + 1 by omega, pow_succ, wp]
  have h4 : w = u * (w ^ 2) ^ (k + 1) := by
    rw [h3, ← mul_assoc, hu2, one_mul]
  have h5 : w = g ^ (2 * (k + i * (k + 1)) + 1 : ℤ) := by
    rw [h4, w2, ← zpow_natCast, ← zpow_mul, hu, ← zpow_natCast g p, ← zpow_add]
    congr 1; push_cast [hk]; ring
  apply mem_commutatorSet_of_conj (x : G)
  show w ∈ _
  rw [h5]; exact dih_odd_pow_mem g b c hinv hc _

/-- Single-class cover: if all elements of order `q` of `C(g^q)` are conjugate there to `g^(q+1)`,
then every `h` of order `2q` with `h ^ q` conjugate to `g ^ q` is a commutator. -/
theorem mem_commutatorSet_of_dih_single {q : ℕ} (hq : q % 2 = 1) (g b c : G)
    (hinv : b * g * b⁻¹ = g⁻¹) (hc : c * b * c⁻¹ = g * b) (hg : g ^ (2 * q) = 1)
    (hcov : ∀ y ∈ Subgroup.centralizer {g ^ q}, orderOf y = q →
      ∃ x ∈ Subgroup.centralizer {g ^ q}, x * y * x⁻¹ = g ^ (q + 1))
    (h : G) (hh : orderOf h = 2 * q) (hhq : IsConj (h ^ q) (g ^ q)) : h ∈ commutatorSet G := by
  obtain ⟨x0, hx0⟩ := isConj_iff.1 hhq
  set u : G := g ^ q with hu
  set h' : G := x0 * h * x0⁻¹ with hh'
  have hh'o : orderOf h' = 2 * q := by
    rw [hh', ← MulAut.conj_apply, MulEquiv.orderOf_eq]; exact hh
  have hh'q : h' ^ q = u := by rw [hh', conj_pow]; exact hx0
  have hq0 : 0 < q := by omega
  have h2q : h' ^ (2 * q) = 1 := by rw [← hh'o]; exact pow_orderOf_eq_one _
  have hyo : orderOf (h' ^ (q + 1)) = q := by
    rw [orderOf_pow' _ (by omega), hh'o]
    have : Nat.gcd (2 * q) (q + 1) = 2 := by
      obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
      subst hk
      have : Nat.gcd (2 * (2 * k + 1)) (2 * k + 1 + 1) = 2 * Nat.gcd (2 * k + 1) (k + 1) := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.gcd_mul_left]
      rw [this]
      have : Nat.gcd (2 * k + 1) (k + 1) = 1 := by
        have h1 := Nat.gcd_dvd_left (2 * k + 1) (k + 1)
        have h2 := Nat.gcd_dvd_right (2 * k + 1) (k + 1)
        have h3 : Nat.gcd (2 * k + 1) (k + 1) ∣ 2 * (k + 1) := Dvd.dvd.mul_left h2 2
        have h4 := Nat.dvd_sub h3 h1
        rw [show 2 * (k + 1) - (2 * k + 1) = 1 by omega] at h4
        exact Nat.dvd_one.1 h4
      rw [this]
    rw [this]; omega
  have hcomm : ∀ k : ℕ, h' ^ k ∈ Subgroup.centralizer {u} := by
    intro k
    rw [Subgroup.mem_centralizer_iff]
    intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    rw [← hh'q]; exact (Commute.pow_pow_self h' q k).eq
  obtain ⟨x, hxH, hxy⟩ := hcov _ (hcomm _) hyo
  have hxu : x * u = u * x := by
    have := Subgroup.mem_centralizer_iff.1 hxH u (Set.mem_singleton u); exact this.symm
  have key : x * h' * x⁻¹ = g := by
    have e : h' = h' ^ q * h' ^ (q + 1) := by
      rw [← pow_add, show q + (q + 1) = 2 * q + 1 by ring, pow_succ, h2q, one_mul]
    have e2 : x * h' * x⁻¹ = (x * h' ^ q * x⁻¹) * (x * h' ^ (q + 1) * x⁻¹) := by
      conv_lhs => rw [e]
      group
    have hxu' : x * u * x⁻¹ = u := by rw [hxu, mul_inv_cancel_right]
    rw [e2, hxy, hh'q, hxu', ← pow_add,
      show q + (q + 1) = 2 * q + 1 by ring, pow_succ, hg, one_mul]
  have : g ∈ commutatorSet G := by simpa using dih_odd_pow_mem g b c hinv hc 0
  exact mem_commutatorSet_of_conj x0 (mem_commutatorSet_of_conj x (by rw [key]; exact this))

end CFSG.LeanEval.Ore
