module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Tactic.Group

/-!
# Elements of `C(t) ∩ C(y)` of order divisible by 17 (abstract group theory)

`y` of order 17, `r² = t`, `t² = 1`, `s² = 1`, `s r = r t s` (so `⟨r, s⟩` is dihedral of order 8
with centre `t`), `y` commuting with `r, s`, and `|C(t) ∩ C(y)| ≤ 136`.  Then each element of
`C(t) ∩ C(y)` whose order is divisible by 17 has order 17 or 34, or is `x ~ x t`.
-/

public section

namespace CFSG.LeanEval.Ore.M.Cg17

variable {G : Type*} [Group G] {t y r s : G}

section Rel

variable (hrr : r * r = t) (ht : t * t = 1) (hs : s * s = 1) (hsr : s * r = r * t * s)

include hrr ht in
/-- From `r * r = t` and `t * t = 1` we get `r ^ 4 = 1`. -/
theorem r_pow_four : r ^ 4 = 1 := by
  calc r ^ 4 = (r * r) * (r * r) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = 1 := by rw [hrr, ht]

include hrr in
/-- From `r * r = t` we get `t = r ^ 2`. -/
theorem t_eq_pow : t = r ^ 2 := by rw [← hrr, sq]

include hrr ht hsr in
/-- Dihedral-type relation `s r^k = r^(3k) s` derived from `s r = r t s`. -/
theorem s_mul_r_pow (k : ℕ) : s * r ^ k = r ^ (3 * k) * s := by
  have h3 : s * r = r ^ 3 * s := by
    rw [hsr, ← hrr]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  induction k with
  | zero => simp
  | succ k ih =>
    calc s * r ^ (k + 1) = (s * r ^ k) * r := by rw [pow_succ, ← mul_assoc]
      _ = r ^ (3 * k) * (s * r) := by rw [ih]; group
      _ = r ^ (3 * (k + 1)) * s := by rw [h3]; group

/-- the dihedral subgroup `⟨r, s⟩`, as `{r^i, r^i s}` -/
def dih (r s : G) (hrr4 : r ^ 4 = 1) (hs : s * s = 1)
    (hsr : ∀ k : ℕ, s * r ^ k = r ^ (3 * k) * s) : Subgroup G where
  carrier := {x | ∃ i : ℕ, x = r ^ i ∨ x = r ^ i * s}
  one_mem' := ⟨0, Or.inl (by simp)⟩
  mul_mem' := by
    rintro a b ⟨i, rfl | rfl⟩ ⟨k, rfl | rfl⟩
    · exact ⟨i + k, Or.inl (by rw [pow_add])⟩
    · exact ⟨i + k, Or.inr (by rw [pow_add, mul_assoc])⟩
    · exact ⟨i + 3 * k, Or.inr (by rw [mul_assoc, hsr k, pow_add, mul_assoc])⟩
    · refine ⟨i + 3 * k, Or.inl ?_⟩
      calc r ^ i * s * (r ^ k * s) = r ^ i * (s * r ^ k) * s := by group
        _ = r ^ i * (r ^ (3 * k) * s) * s := by rw [hsr k]
        _ = r ^ (i + 3 * k) * (s * s) := by rw [pow_add]; group
        _ = r ^ (i + 3 * k) := by rw [hs, mul_one]
  inv_mem' := by
    rintro a ⟨i, rfl | rfl⟩
    · refine ⟨3 * i, Or.inl ?_⟩
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_add, show i + 3 * i = 4 * i by ring, pow_mul, hrr4, one_pow]
    · refine ⟨9 * i, Or.inr ?_⟩
      refine inv_eq_of_mul_eq_one_right ?_
      calc r ^ i * s * (r ^ (9 * i) * s) = r ^ i * (s * r ^ (9 * i)) * s := by group
        _ = r ^ i * (r ^ (3 * (9 * i)) * s) * s := by rw [hsr]
        _ = r ^ (i + 27 * i) * (s * s) := by rw [show 3 * (9 * i) = 27 * i by ring, pow_add]; group
        _ = 1 := by
          rw [hs, mul_one, show i + 27 * i = 4 * (7 * i) by ring, pow_mul, hrr4, one_pow]


/-- Every element of the dihedral subgroup `⟨r, s⟩` has `q ^ 4 = 1`. -/
theorem dih_pow_four {r s : G} (hrr4 : r ^ 4 = 1) (hs : s * s = 1)
    (hsr : ∀ k : ℕ, s * r ^ k = r ^ (3 * k) * s) {q : G}
    (hq : q ∈ dih r s hrr4 hs hsr) : q ^ 4 = 1 := by
  obtain ⟨i, rfl | rfl⟩ := hq
  · rw [← pow_mul, mul_comm, pow_mul, hrr4, one_pow]
  · have h2 : (r ^ i * s) * (r ^ i * s) = 1 := by
      calc (r ^ i * s) * (r ^ i * s) = r ^ i * (s * r ^ i) * s := by group
        _ = r ^ (i + 3 * i) * (s * s) := by rw [hsr i, pow_add]; group
        _ = 1 := by
          rw [hs, mul_one, show i + 3 * i = 4 * i by ring, pow_mul, hrr4, one_pow]
    calc (r ^ i * s) ^ 4 = ((r ^ i * s) * (r ^ i * s)) * ((r ^ i * s) * (r ^ i * s)) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := by rw [h2, mul_one]

/-- Covering lemma at the prime 17: in `C(t) ∩ C(y)` (with `|C(t) ∩ C(y)| ≤ 136`, `y` of order 17), an
element of order divisible by 17 has order 17 or 34, or is conjugate to `x t`. -/
theorem cover17 [Finite G] (hy : orderOf y = 17) (hrr : r * r = t) (ht : t * t = 1) (ht1 : t ≠ 1)
    (hs : s * s = 1) (hsr : s * r = r * t * s) (hyr : y * r = r * y) (hys : y * s = s * y)
    (hC : Nat.card (Subgroup.centralizer ({t} : Set G) ⊓ Subgroup.centralizer ({y} : Set G) :
      Subgroup G) ≤ 136) :
    ∀ x ∈ (Subgroup.centralizer ({t} : Set G) ⊓ Subgroup.centralizer ({y} : Set G) :
      Subgroup G), 17 ∣ orderOf x → orderOf x = 17 ∨ orderOf x = 34 ∨ ∃ w, w * x * w⁻¹ = x * t := by
  have htp : t = r ^ 2 := t_eq_pow hrr
  have hr4 : r ^ 4 = 1 := r_pow_four hrr ht
  have hsk : ∀ k : ℕ, s * r ^ k = r ^ (3 * k) * s := s_mul_r_pow hrr ht hsr
  subst htp
  set Q := dih r s hr4 hs hsk with hQ
  set C := (Subgroup.centralizer ({r ^ 2} : Set G) ⊓ Subgroup.centralizer ({y} : Set G) :
      Subgroup G) with hCdef
  have hy17 : y ^ 17 = 1 := hy ▸ pow_orderOf_eq_one y
  have hrQ : r ∈ Q := ⟨1, Or.inl (pow_one r).symm⟩
  have hsQ : s ∈ Q := ⟨0, Or.inr (by simp)⟩
  have hr6 : r ^ 6 = r ^ 2 := by
    rw [show 6 = 2 + 4 by norm_num, pow_add, hr4, mul_one]
  have hyri : ∀ i : ℕ, y * r ^ i = r ^ i * y := fun i =>
    ((Commute.pow_right (show Commute y r from hyr) i)).eq
  have hQy : ∀ q ∈ Q, y * q = q * y := by
    rintro q ⟨i, rfl | rfl⟩
    · exact hyri i
    · rw [← mul_assoc, hyri i, mul_assoc, hys, ← mul_assoc]
  have hsr2 : s * r ^ 2 = r ^ 2 * s := by rw [hsk 2, show 3 * 2 = 6 by norm_num, hr6]
  have hQt : ∀ q ∈ Q, r ^ 2 * q = q * r ^ 2 := by
    rintro q ⟨i, rfl | rfl⟩
    · rw [← pow_add, ← pow_add, add_comm]
    · rw [← mul_assoc, ← pow_add, add_comm, pow_add, mul_assoc, ← hsr2, ← mul_assoc]
  have hQC : ∀ q ∈ Q, q ∈ C := fun q hq =>
    Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 (hQt q hq).symm,
      Subgroup.mem_centralizer_singleton_iff.2 (hQy q hq).symm⟩
  have hq4 : ∀ q ∈ Q, q ^ 4 = 1 := fun q hq => dih_pow_four hr4 hs hsk hq
  have hor : orderOf r = 4 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := r) (by simpa using ht1) (by simpa using hr4)
    simpa using this
  have hsn : s ∉ Subgroup.zpowers r := by
    intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
    have hc : s * r = r * s := by
      rw [← hk]; exact ((Commute.refl r).zpow_left k).symm.eq.symm ▸ rfl
    have h1 := hsk 1
    rw [mul_one, pow_one, hc] at h1
    have h3 : r = r ^ 3 := mul_right_cancel h1
    have h4 : r * 1 = r * r ^ 2 := by
      rw [mul_one]; exact h3.trans (pow_succ' r 2)
    exact ht1 (mul_left_cancel h4).symm
  haveI : Finite Q := inferInstance
  have h4 : 4 ∣ Nat.card Q := by
    have := Subgroup.card_dvd_of_le (show Subgroup.zpowers r ≤ Q from
      (Subgroup.zpowers_le).2 hrQ)
    rwa [Nat.card_zpowers, hor] at this
  have hQ8 : 8 ≤ Nat.card Q := by
    by_contra hlt
    have hpos : 0 < Nat.card Q := Nat.card_pos
    have h44 : Nat.card Q = 4 := by omega
    have hle : Subgroup.zpowers r ≤ Q := (Subgroup.zpowers_le).2 hrQ
    have heq : Subgroup.zpowers r = Q := Subgroup.eq_of_le_of_card_ge hle (by
      rw [h44, Nat.card_zpowers, hor])
    exact hsn (heq ▸ hsQ)
  have hzp : ∀ u ∈ Subgroup.zpowers y, u ^ 17 = 1 := fun u hu =>
    orderOf_dvd_iff_pow_eq_one.1 (hy ▸ orderOf_dvd_of_mem_zpowers hu)
  have hzpc : ∀ u ∈ Subgroup.zpowers y, ∀ q ∈ Q, q * u = u * q := by
    intro u hu q hq
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
    exact ((Commute.zpow_right (show Commute q y from (hQy q hq).symm) n)).eq
  let f : Q × Subgroup.zpowers y → G := fun a => (a.1 : G) * (a.2 : G)
  have hf : Function.Injective f := by
    rintro ⟨⟨q, hq⟩, ⟨u, hu⟩⟩ ⟨⟨q', hq'⟩, ⟨u', hu'⟩⟩ h
    have h' : q * u = q' * u' := h
    have e1 : q'⁻¹ * q * u = u' := by rw [mul_assoc, h']; group
    have e2 : q'⁻¹ * q = u' * u⁻¹ := eq_mul_inv_of_mul_eq e1
    have hzQ : q'⁻¹ * q ∈ Q := Q.mul_mem (Q.inv_mem hq') hq
    have hzY : q'⁻¹ * q ∈ Subgroup.zpowers y := e2 ▸ (Subgroup.zpowers y).mul_mem hu'
      ((Subgroup.zpowers y).inv_mem hu)
    have d17 : orderOf (q'⁻¹ * q) ∣ 17 := hy ▸ orderOf_dvd_of_mem_zpowers hzY
    have d4 : orderOf (q'⁻¹ * q) ∣ 4 := orderOf_dvd_of_pow_eq_one (hq4 _ hzQ)
    have h1 : orderOf (q'⁻¹ * q) ∣ Nat.gcd 17 4 := Nat.dvd_gcd d17 d4
    have h1' : orderOf (q'⁻¹ * q) = 1 := Nat.dvd_one.1 (by simpa using h1)
    have hqq : q'⁻¹ * q = 1 := orderOf_eq_one_iff.1 h1'
    have hq_eq : q = q' := by
      have := congrArg (q' * ·) hqq
      simpa using this
    subst hq_eq
    have : u = u' := by simpa using h'
    subst this
    rfl
  have hyC : y ∈ C := Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 (hyri 2),
    Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
  have hzC : ∀ u ∈ Subgroup.zpowers y, u ∈ C := fun u hu =>
    (Subgroup.zpowers_le (H := C)).2 hyC hu
  have hsub : Set.range f ⊆ (C : Set G) := by
    rintro _ ⟨⟨⟨q, hq⟩, ⟨u, hu⟩⟩, rfl⟩
    exact C.mul_mem (hQC q hq) (hzC u hu)
  have hcardrange : Nat.card (Set.range f) = Nat.card Q * 17 := by
    rw [Nat.card_range_of_injective hf, Nat.card_prod, Nat.card_zpowers, hy]
  have hrange : Set.range f = (C : Set G) := by
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hcardrange]
    show Nat.card C ≤ _
    omega
  intro x hx h17
  have hxr : x ∈ Set.range f := hrange ▸ hx
  obtain ⟨⟨⟨p, hp⟩, ⟨u, hu⟩⟩, rfl⟩ := hxr
  show orderOf (p * u) = 17 ∨ orderOf (p * u) = 34 ∨ ∃ w, w * (p * u) * w⁻¹ = p * u * r ^ 2
  have hpu : Commute p u := (hzpc u hu p hp)
  have hp4 := hq4 p hp
  have hu17 := hzp u hu
  have hx68 : (p * u) ^ 68 = 1 := by
    rw [hpu.mul_pow, show 68 = 4 * 17 by norm_num, pow_mul, hp4, one_pow, one_mul,
      mul_comm 4 17, pow_mul, hu17, one_pow]
  have hdvd : orderOf (p * u) ∣ 68 := orderOf_dvd_of_pow_eq_one hx68
  change 17 ∣ orderOf (p * u) at h17
  obtain ⟨k, hk⟩ := h17
  have hk4 : k ∣ 4 := by
    rw [hk, show 68 = 17 * 4 by norm_num] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hdvd
  have hk' : k = 1 ∨ k = 2 ∨ k = 4 := by
    have h := Nat.mem_divisors.2 ⟨hk4, (by norm_num : (4 : ℕ) ≠ 0)⟩
    rw [show Nat.divisors 4 = {1, 2, 4} by decide] at h
    simpa using h
  rcases hk' with rfl | rfl | rfl
  · left; omega
  · right; left; omega
  · right; right
    have hcommu : ∀ n : ℕ, (p * u) ^ n = p ^ n * u ^ n := fun n => hpu.mul_pow n
    -- p is `r^i` with i odd, else the order would divide 34
    have hnot : ¬ p ^ 2 = 1 := by
      intro h2
      have : (p * u) ^ 34 = 1 := by
        rw [hcommu, show 34 = 2 * 17 by norm_num, pow_mul, h2, one_pow, one_mul, mul_comm 2 17,
          pow_mul, hu17, one_pow]
      have := orderOf_dvd_of_pow_eq_one this
      rw [hk] at this
      omega
    obtain ⟨i, rfl | rfl⟩ := hp
    · obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' i
      · exfalso; apply hnot
        rw [← pow_mul, hm, show 2 * m * 2 = 4 * m by ring, pow_mul, hr4, one_pow]
      · have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
        refine ⟨s, ?_⟩
        rw [hs']
        have hsu : s * u = u * s := by
          obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
          exact ((Commute.zpow_right (show Commute s y from hys.symm) n)).eq
        have hur : ∀ n : ℕ, u * r ^ n = r ^ n * u := fun n =>
          (hzpc u hu (r ^ n) ⟨n, Or.inl rfl⟩).symm
        have e3 : r ^ (3 * i) = r ^ i * r ^ 2 := by
          rw [← pow_add, hm, show 3 * (2 * m + 1) = (2 * m + 1) + 2 + 4 * m by ring, pow_add,
            pow_mul, hr4, one_pow, mul_one]
        calc s * (r ^ i * u) * s = (s * r ^ i) * u * s := by group
          _ = r ^ (3 * i) * s * u * s := by rw [hsk i]
          _ = r ^ (3 * i) * (u * (s * s)) := by rw [mul_assoc (r ^ (3 * i)) s u, hsu]; group
          _ = r ^ i * u * r ^ 2 := by
            rw [hs, mul_one, e3, mul_assoc, mul_assoc, hur 2]
    · exfalso; apply hnot
      calc (r ^ i * s) ^ 2 = (r ^ i * s) * (r ^ i * s) := sq _
        _ = r ^ i * (s * r ^ i) * s := by group
        _ = r ^ (i + 3 * i) * (s * s) := by rw [hsk i, pow_add]; group
        _ = 1 := by
          rw [hs, mul_one, show i + 3 * i = 4 * i by ring, pow_mul, hr4, one_pow]

end Rel

end CFSG.LeanEval.Ore.M.Cg17
