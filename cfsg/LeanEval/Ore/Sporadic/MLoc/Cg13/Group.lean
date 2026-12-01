module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.Prime
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Sylow2
public import LeanEval.Ore.Sporadic.Local.Sylow

/-!
# Elements of `C(t) ∩ C(y)` of order divisible by 13 (abstract group theory)

`y` of order 13, `a^4 = t`, `t² = 1`, `b² = 1`, `b a = a³ b` (so `⟨a, b⟩` is semidihedral of order 16
with centre `t`), an element `e` of order 3 in `C(t) ∩ C(y)`, and `|C(t) ∩ C(y)| ≤ 624`.
Then each element of `C(t) ∩ C(y)` of order divisible by 13 and not by 3 has order 13, 26 or 104,
or is conjugate to `x t` by an element of the centraliser.
-/

public section

namespace CFSG.LeanEval.Ore.M.Cg13

variable {G : Type*} [Group G]

/-- In the semidihedral relations `b a^k = a^(3k) b` with `a^8 = 1`, one has `a^k b = b a^(3k)`. -/
theorem sd_comm {a b : G} (ha8 : a ^ 8 = 1)
    (hba : ∀ k : ℕ, b * a ^ k = a ^ (3 * k) * b) (k : ℕ) : a ^ k * b = b * a ^ (3 * k) := by
  have h := hba (3 * k)
  have e : a ^ (3 * (3 * k)) = a ^ k := by
    rw [show 3 * (3 * k) = k + 8 * k by ring, pow_add, pow_mul, ha8, one_pow, mul_one]
  rw [e] at h
  exact h.symm

/-- the semidihedral subgroup `⟨a, b⟩`, as `{a^i, b a^i}` -/
def sd (a b : G) (ha8 : a ^ 8 = 1) (hb : b * b = 1)
    (hba : ∀ k : ℕ, b * a ^ k = a ^ (3 * k) * b) : Subgroup G where
  carrier := {x | ∃ i : ℕ, x = a ^ i ∨ x = b * a ^ i}
  one_mem' := ⟨0, Or.inl (by simp)⟩
  mul_mem' := by
    have hab := sd_comm ha8 hba
    rintro x y ⟨i, rfl | rfl⟩ ⟨k, rfl | rfl⟩
    · exact ⟨i + k, Or.inl (by rw [pow_add])⟩
    · refine ⟨3 * i + k, Or.inr ?_⟩
      rw [← mul_assoc, hab i, mul_assoc, ← pow_add]
    · exact ⟨i + k, Or.inr (by rw [pow_add, mul_assoc])⟩
    · refine ⟨3 * i + k, Or.inl ?_⟩
      calc b * a ^ i * (b * a ^ k) = b * (a ^ i * b) * a ^ k := by group
        _ = b * (b * a ^ (3 * i)) * a ^ k := by rw [hab i]
        _ = (b * b) * a ^ (3 * i + k) := by rw [pow_add]; group
        _ = a ^ (3 * i + k) := by rw [hb, one_mul]
  inv_mem' := by
    have hab := sd_comm ha8 hba
    rintro x ⟨i, rfl | rfl⟩
    · refine ⟨7 * i, Or.inl ?_⟩
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_add, show i + 7 * i = 8 * i by ring, pow_mul, ha8, one_pow]
    · refine ⟨21 * i, Or.inr ?_⟩
      refine inv_eq_of_mul_eq_one_right ?_
      calc b * a ^ i * (b * a ^ (21 * i)) = b * (a ^ i * b) * a ^ (21 * i) := by group
        _ = b * (b * a ^ (3 * i)) * a ^ (21 * i) := by rw [hab i]
        _ = (b * b) * a ^ (3 * i + 21 * i) := by rw [pow_add]; group
        _ = 1 := by
          rw [hb, one_mul, show 3 * i + 21 * i = 8 * (3 * i) by ring, pow_mul, ha8, one_pow]

/-- Every element of the semidihedral subgroup `⟨a, b⟩` has `q ^ 8 = 1`. -/
theorem sd_pow_eight {a b : G} (ha8 : a ^ 8 = 1) (hb : b * b = 1)
    (hba : ∀ k : ℕ, b * a ^ k = a ^ (3 * k) * b) {q : G} (hq : q ∈ sd a b ha8 hb hba) :
    q ^ 8 = 1 := by
  have hab := sd_comm ha8 hba
  obtain ⟨i, rfl | rfl⟩ := hq
  · rw [← pow_mul, mul_comm, pow_mul, ha8, one_pow]
  · have h2 : (b * a ^ i) * (b * a ^ i) = a ^ (4 * i) := by
      calc (b * a ^ i) * (b * a ^ i) = b * (a ^ i * b) * a ^ i := by group
        _ = (b * b) * a ^ (3 * i + i) := by rw [hab i, pow_add]; group
        _ = a ^ (4 * i) := by rw [hb, one_mul, show 3 * i + i = 4 * i by ring]
    calc (b * a ^ i) ^ 8 = ((b * a ^ i) * (b * a ^ i)) ^ 4 := by
          rw [← sq, ← pow_mul]
      _ = 1 := by
          rw [h2, ← pow_mul, show 4 * i * 4 = 8 * (2 * i) by ring, pow_mul, ha8, one_pow]


/-- Covering lemma at the prime 13: in `C(t) ∩ C(y)` (with `|C(t) ∩ C(y)| ≤ 624`, `y` of order 13), an
element of order divisible by 13 but not 3 has order 13, 26 or 104, or is conjugate to `x t`. -/
theorem cover13 [Finite G] {t y a b e : G} (hy : orderOf y = 13) (ha4 : a ^ 4 = t) (ht1 : t ≠ 1)
    (ht2 : t * t = 1) (hb : b * b = 1) (hba : b * a = a ^ 3 * b) (hya : y * a = a * y)
    (hyb : y * b = b * y) (he : orderOf e = 3) (het : e * t = t * e) (hey : e * y = y * e)
    (hC : Nat.card (Subgroup.centralizer ({t} : Set G) ⊓ Subgroup.centralizer ({y} : Set G) :
      Subgroup G) ≤ 624) :
    ∀ x ∈ (Subgroup.centralizer ({t} : Set G) ⊓ Subgroup.centralizer ({y} : Set G) :
      Subgroup G), 13 ∣ orderOf x → ¬ 3 ∣ orderOf x →
      orderOf x = 13 ∨ orderOf x = 26 ∨ orderOf x = 104 ∨ ∃ w, w * x * w⁻¹ = x * t := by
  subst ha4
  have ha8 : a ^ 8 = 1 := by rw [show 8 = 4 + 4 by norm_num, pow_add]; exact ht2
  have hba' : ∀ k : ℕ, b * a ^ k = a ^ (3 * k) * b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc b * a ^ (k + 1) = (b * a ^ k) * a := by rw [pow_succ, ← mul_assoc]
        _ = a ^ (3 * k) * (b * a) := by rw [ih]; group
        _ = a ^ (3 * (k + 1)) * b := by rw [hba, ← mul_assoc, ← pow_add, show 3 * k + 3 = 3 * (k + 1) by ring]
  have hab := sd_comm ha8 hba'
  set P := sd a b ha8 hb hba' with hP
  set C := (Subgroup.centralizer ({a ^ 4} : Set G) ⊓ Subgroup.centralizer ({y} : Set G) :
      Subgroup G) with hCdef
  have haP : a ∈ P := ⟨1, Or.inl (pow_one a).symm⟩
  have hbP : b ∈ P := ⟨0, Or.inr (by simp)⟩
  have hya' : ∀ i : ℕ, y * a ^ i = a ^ i * y := fun i =>
    (Commute.pow_right (show Commute y a from hya) i).eq
  have hyP : ∀ q ∈ P, y * q = q * y := by
    rintro q ⟨i, rfl | rfl⟩
    · exact hya' i
    · rw [← mul_assoc, hyb, mul_assoc, hya' i, ← mul_assoc]
  have hbt : b * a ^ 4 = a ^ 4 * b := by
    rw [hba' 4, show 3 * 4 = 4 + 8 by norm_num, pow_add, ha8, mul_one]
  have htP : ∀ q ∈ P, a ^ 4 * q = q * a ^ 4 := by
    rintro q ⟨i, rfl | rfl⟩
    · rw [← pow_add, ← pow_add, add_comm]
    · rw [← mul_assoc, ← hbt, mul_assoc, ← pow_add, mul_assoc, ← pow_add, add_comm]
  have hPC : ∀ q ∈ P, q ∈ C := fun q hq =>
    Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 (htP q hq).symm,
      Subgroup.mem_centralizer_singleton_iff.2 (hyP q hq).symm⟩
  have hPle : P ≤ C := fun q hq => hPC q hq
  have hao : orderOf a = 8 := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have := orderOf_eq_prime_pow (p := 2) (n := 2) (x := a) (by simpa using ht1)
      (by simpa using ha8)
    simpa using this
  have hbn : b ∉ Subgroup.zpowers a := by
    intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
    have hc : b * a = a * b := by
      rw [← hk]; exact ((Commute.refl a).zpow_left k).symm.eq.symm ▸ rfl
    have h1 : a * b = a ^ 3 * b := by rw [← hc]; exact hba
    have h3 : a = a ^ 3 := mul_right_cancel h1
    have h4 : a * 1 = a * a ^ 2 := by rw [mul_one]; exact h3.trans (pow_succ' a 2)
    have h5 : a ^ 2 = 1 := (mul_left_cancel h4).symm
    apply ht1
    rw [show 4 = 2 * 2 by norm_num, pow_mul, h5, one_pow]
  have hP16 : Nat.card P = 16 := by
    have hle : Subgroup.zpowers a ≤ P := (Subgroup.zpowers_le).2 haP
    have h8 : 8 ∣ Nat.card P := by
      have := Subgroup.card_dvd_of_le hle
      rwa [Nat.card_zpowers, hao] at this
    have hge : 16 ≤ Nat.card P := by
      by_contra hlt
      have hpos : 0 < Nat.card P := Nat.card_pos
      have h88 : Nat.card P = 8 := by omega
      have heq : Subgroup.zpowers a = P := Subgroup.eq_of_le_of_card_ge hle (by
        rw [h88, Nat.card_zpowers, hao])
      exact hbn (heq ▸ hbP)
    have hlt : Nat.card P ≤ 16 := by
      let f : Fin 8 × Bool → P := fun z =>
        if z.2 then ⟨b * a ^ (z.1 : ℕ), (z.1 : ℕ), Or.inr rfl⟩ else ⟨a ^ (z.1 : ℕ), (z.1 : ℕ), Or.inl rfl⟩
      have hf : Function.Surjective f := by
        rintro ⟨q, i, rfl | rfl⟩
        · refine ⟨(⟨i % 8, Nat.mod_lt _ (by norm_num)⟩, false), ?_⟩
          apply Subtype.ext
          simp only [f]
          show a ^ (i % 8) = a ^ i
          have := pow_mod_orderOf a i
          rw [hao] at this
          exact this
        · refine ⟨(⟨i % 8, Nat.mod_lt _ (by norm_num)⟩, true), ?_⟩
          apply Subtype.ext
          simp only [f]
          show b * a ^ (i % 8) = b * a ^ i
          have := pow_mod_orderOf a i
          rw [hao] at this
          rw [this]
      have := Nat.card_le_card_of_surjective f hf
      simpa [Nat.card_prod] using this
    omega
  have hyC : y ∈ C := Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 (hya' 4),
    Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
  have heC : e ∈ C := Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 het,
    Subgroup.mem_centralizer_singleton_iff.2 hey⟩
  have hCcard : Nat.card C = 624 := by
    have d13 : 13 ∣ Nat.card C := hy ▸ Subgroup.orderOf_dvd_natCard C hyC
    have d3 : 3 ∣ Nat.card C := he ▸ Subgroup.orderOf_dvd_natCard C heC
    have d16 : 16 ∣ Nat.card C := hP16 ▸ Subgroup.card_dvd_of_le hPle
    have h39 : 13 * 3 ∣ Nat.card C := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d13 d3
    have h624 : 13 * 3 * 16 ∣ Nat.card C :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h39 d16
    have hle := Nat.le_of_dvd (Nat.card_pos (α := C)) h624
    omega
  have hCy : ∀ z ∈ C, z * y = y * z := fun z hz =>
    Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 hz).2
  have hCt : ∀ z ∈ C, z * a ^ 4 = a ^ 4 * z := fun z hz =>
    Subgroup.mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 hz).1
  have hsyl : ∀ v ∈ C, ∀ n : ℕ, orderOf v = 2 ^ n →
      ∃ c ∈ C, c * v * c⁻¹ ∈ P := by
    intro v hv n hn
    have hRp : IsPGroup 2 (Subgroup.zpowers v) :=
      IsPGroup.of_card (n := n) (by rw [Nat.card_zpowers, hn])
    have hRle : Subgroup.zpowers v ≤ C := (Subgroup.zpowers_le).2 hv
    obtain ⟨c, hc, hcv⟩ := CFSG.LeanEval.Ore.M.NonReal.exists_conj_into_two_subgroup (T := P)
      (L := C) (R := Subgroup.zpowers v) (k := 4) hPle (by rw [hP16]; norm_num)
      (by rw [hCcard]; norm_num) hRle hRp
    exact ⟨c, hc, hcv v (Subgroup.mem_zpowers v)⟩
  intro x hx h13 h3
  have hxo : orderOf x ∣ 624 := hCcard ▸ Subgroup.orderOf_dvd_natCard C hx
  obtain ⟨m, hm⟩ := h13
  have hm48 : m ∣ 48 := by
    rw [hm, show 624 = 13 * 48 by norm_num] at hxo
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hxo
  have h3m : ¬ 3 ∣ m := fun h => h3 (hm ▸ Dvd.dvd.mul_left h 13)
  have hmc : m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 16 := by
    have h := Nat.mem_divisors.2 ⟨hm48, (by norm_num : (48 : ℕ) ≠ 0)⟩
    rw [show Nat.divisors 48 = {1, 2, 3, 4, 6, 8, 12, 16, 24, 48} by decide] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hv13 : ∀ n : ℕ, m = n → orderOf (x ^ 13) = n := by
    rintro n rfl
    rw [orderOf_pow_of_dvd (by norm_num) (by rw [hm]; exact dvd_mul_right 13 m), hm]
    simp
  rcases hmc with rfl | rfl | rfl | rfl | rfl
  · left; omega
  · right; left; omega
  · -- order 52
    right; right; right
    have hv := hv13 4 rfl
    have hx52 : x ^ 52 = 1 := by
      have := pow_orderOf_eq_one x
      rwa [hm] at this
    set v := x ^ 13 with hvdef
    set u := x ^ 40 with hudef
    have hxvu : x = v * u := by
      rw [hvdef, hudef, ← pow_add, show 13 + 40 = 52 + 1 by norm_num, pow_add, hx52, one_mul,
        pow_one]
    have hvu : v * u = u * v := by rw [hvdef, hudef, ← pow_add, ← pow_add, add_comm]
    have hv4 : v ^ 4 = 1 := by
      have := pow_orderOf_eq_one v
      rwa [hv] at this
    have hv2 : v ^ 2 ≠ 1 := by
      intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [hv] at this
      omega
    obtain ⟨c, hc, hcv⟩ := hsyl v (Subgroup.pow_mem C hx 13) 2 (by rw [hv]; norm_num)
    have hcv4 : (c * v * c⁻¹) ^ 4 = 1 := by rw [conj_pow, hv4]; group
    have hcv2 : (c * v * c⁻¹) ^ 2 ≠ 1 := by
      intro h
      rw [conj_pow] at h
      apply hv2
      have := congrArg (fun z => c⁻¹ * z * c) h
      simpa [mul_assoc] using this
    -- a witness `w ∈ P` with `w v' w⁻¹ = v' t`
    obtain ⟨w, hwP, hw⟩ : ∃ w ∈ P, w * (c * v * c⁻¹) * w⁻¹ = (c * v * c⁻¹) * a ^ 4 := by
      generalize c * v * c⁻¹ = v' at hcv hcv4 hcv2
      have hpm : ∀ n : ℕ, a ^ n = 1 ↔ 8 ∣ n := fun n => by
        rw [← hao]; exact orderOf_dvd_iff_pow_eq_one.symm
      obtain ⟨i, rfl | rfl⟩ := hcv
      · refine ⟨b, hbP, ?_⟩
        have h4 : a ^ (i * 4) = 1 := by rw [pow_mul]; exact hcv4
        have h2 : a ^ (i * 2) ≠ 1 := by rw [pow_mul]; exact hcv2
        rw [hpm] at h4
        rw [Ne, hpm] at h2
        have hi : i % 4 = 2 := by omega
        have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
        rw [hb', hba' i, mul_assoc, hb, mul_one, ← pow_add, pow_eq_pow_iff_modEq, hao]
        unfold Nat.ModEq
        omega
      · refine ⟨a ^ 2, ⟨2, Or.inl rfl⟩, ?_⟩
        have hinv : (a ^ 2)⁻¹ = a ^ 6 :=
          inv_eq_of_mul_eq_one_right (by rw [← pow_add]; exact ha8)
        rw [hinv]
        calc a ^ 2 * (b * a ^ i) * a ^ 6 = (a ^ 2 * b) * a ^ i * a ^ 6 := by group
          _ = (b * a ^ (3 * 2)) * a ^ i * a ^ 6 := by rw [hab 2]
          _ = b * a ^ (3 * 2 + i + 6) := by rw [pow_add, pow_add]; group
          _ = b * a ^ (i + 4) := by
            congr 1
            rw [pow_eq_pow_iff_modEq, hao]
            unfold Nat.ModEq
            omega
          _ = b * a ^ i * a ^ 4 := by rw [pow_add]; group
    have hwC : w ∈ C := hPle hwP
    -- `w' = c⁻¹ w c` conjugates `v` to `v t`
    have hcC : c⁻¹ ∈ C := C.inv_mem hc
    have hw' : (c⁻¹ * w * c) * v * (c⁻¹ * w * c)⁻¹ = v * a ^ 4 := by
      have e1 : c⁻¹ * (w * (c * v * c⁻¹) * w⁻¹) * c = (c⁻¹ * w * c) * v * (c⁻¹ * w * c)⁻¹ := by
        group
      rw [← e1, hw]
      have : c⁻¹ * (c * v * c⁻¹ * a ^ 4) * c = v * (c⁻¹ * a ^ 4 * c) := by group
      rw [this]
      have hct : c⁻¹ * a ^ 4 * c = a ^ 4 := by
        have := hCt c hc
        rw [mul_assoc, ← this]; group
      rw [hct]
    -- the 13-part `u` of `x` is a power of `y`
    have hu13 : u ^ 13 = 1 := by
      rw [hudef, ← pow_mul, show 40 * 13 = 52 * 10 by norm_num, pow_mul, hx52, one_pow]
    have hu1 : u ≠ 1 := by
      intro h
      rw [h, mul_one] at hxvu
      have e : x ^ 13 = x * x ^ 12 := pow_succ' x 12
      have : x * x ^ 12 = x * 1 := by rw [← e, ← hvdef, ← hxvu, mul_one]
      have h12 : x ^ 12 = 1 := mul_left_cancel this
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h12)
      omega
    haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    have huo : orderOf u = 13 := orderOf_eq_prime hu13 hu1
    have huC : u ∈ C := Subgroup.pow_mem C hx 40
    let uC : ↥C := ⟨u, huC⟩
    let yC : ↥C := ⟨y, hyC⟩
    have huCo : orderOf uC = 13 := by rw [Subgroup.orderOf_mk]; exact huo
    have hyCo : orderOf yC = 13 := by rw [Subgroup.orderOf_mk]; exact hy
    obtain ⟨z, k, -, -, hz⟩ := CFSG.LeanEval.Ore.exists_conj_eq_pow (by norm_num)
      (by rw [hCcard]; norm_num) (by rw [hCcard]; norm_num) hyCo huCo
    have hz' : (z : G) * u * (z : G)⁻¹ = y ^ k := by simpa using congrArg Subtype.val hz
    have hzy : (z : G) * y ^ k * (z : G)⁻¹ = y ^ k := by
      have := (Commute.pow_right (show Commute (z : G) y from hCy z z.2) k).eq
      rw [this]; group
    have huy : u = y ^ k := by
      have h1 : (z : G) * u * (z : G)⁻¹ = (z : G) * y ^ k * (z : G)⁻¹ := by rw [hz', hzy]
      exact (MulAut.conj (z : G)).injective (by simpa [MulAut.conj_apply] using h1)
    have hwy : ∀ q ∈ C, q * u = u * q := fun q hq => by
      rw [huy]; exact (Commute.pow_right (show Commute q y from hCy q hq) k).eq
    have hut : u * a ^ 4 = a ^ 4 * u := by
      rw [huy]; exact (Commute.pow_left (show Commute y (a ^ 4) from hya' 4) k).eq
    have hw'C : c⁻¹ * w * c ∈ C := C.mul_mem (C.mul_mem hcC hwC) hc
    refine ⟨c⁻¹ * w * c, ?_⟩
    have key : (c⁻¹ * w * c) * (v * u) * (c⁻¹ * w * c)⁻¹ = v * u * a ^ 4 := by
      calc (c⁻¹ * w * c) * (v * u) * (c⁻¹ * w * c)⁻¹
          = ((c⁻¹ * w * c) * v * (c⁻¹ * w * c)⁻¹) * ((c⁻¹ * w * c) * u * (c⁻¹ * w * c)⁻¹) := by
            group
        _ = (v * a ^ 4) * u := by
            rw [hw', mul_inv_eq_iff_eq_mul.2 (hwy _ hw'C)]
        _ = v * u * a ^ 4 := by rw [mul_assoc, ← hut, ← mul_assoc]
    rw [← hxvu] at key
    exact key
  · right; right; left; omega
  · -- order 208
    exfalso
    have hv := hv13 16 rfl
    obtain ⟨c, hc, hcv⟩ := hsyl (x ^ 13) (Subgroup.pow_mem C hx 13) 4 (by rw [hv]; norm_num)
    have h8 := sd_pow_eight ha8 hb hba' hcv
    rw [conj_pow] at h8
    have h8' : (x ^ 13) ^ 8 = 1 := by
      have := congrArg (fun z => c⁻¹ * z * c) h8
      simpa [mul_assoc] using this
    have := orderOf_dvd_of_pow_eq_one h8'
    rw [hv] at this
    omega

end CFSG.LeanEval.Ore.M.Cg13
