module

public import LeanEval.Ore.Sporadic.Local.SevenS
public import LeanEval.Ore.Sporadic.Local.SevenSPCore
public import LeanEval.Ore.Sporadic.Local.Coprime
public import Mathlib.Data.Int.GCD

/-!
# 7S assembly for `p = 7`

Assembles 7S-1…7S-4 inside a group `C = C(z)`: `winv_of_small_fix` (an involution with
`C_R(w) ≤ Z` inverts `R / Z`), `sevenB_local` (local part of 7S-7: a `7'`-element of `C(z)` has a
`C(z)`-conjugate commuting with `w`), and `exists_involution_commute_of_sevenB_generic`: every `g`
with `7 ∥ o(g)` and `g^{o/7}` conjugate to `z` commutes with some involution.  The prime-generic
version is in `SevenSAssemblyP`.
-/

public section

namespace CFSG.LeanEval.Ore

/-- 7S-2 applied inside a group `C`: with `Z ≤ R` central of odd order and `C_R(w) ≤ Z`, the
involution `w` inverts `R ⧸ Z`. -/
theorem winv_of_small_fix {C : Type*} [Group C] [Finite C] (R : Subgroup C) [R.Normal]
    (Z : Subgroup C) (hZR : Z ≤ R) (hZc : ∀ u ∈ Z, ∀ c : C, c * u = u * c)
    (hZodd : Odd (Nat.card Z)) (w : C) (hw2 : w * w = 1)
    (hfix : ∀ r ∈ R, r * w = w * r → r ∈ Z) : ∀ r ∈ R, w * r * w⁻¹ * r ∈ Z := by
  haveI hZn : Z.Normal := ⟨fun u hu g => by
    rw [hZc u hu g, mul_inv_cancel_right]; exact hu⟩
  haveI : (Z.subgroupOf R).Normal := hZn.subgroupOf R
  have hwi : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw2
  have hcard : Nat.card (Z.subgroupOf R) = Nat.card Z :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZR).toEquiv
  have key := inv_on_quot_of_small_fix (Z.subgroupOf R) (hcard ▸ hZodd) (MulAut.conjNormal w)
    (by
      intro r
      apply Subtype.ext
      simp only [MulAut.conjNormal_apply]
      show w * (w * (r : C) * w⁻¹) * w⁻¹ = r
      have : w * (w * (r : C) * w⁻¹) * w⁻¹ = (w * w) * r * (w * w)⁻¹ := by group
      rw [this, hw2]; simp)
    (by
      intro n hn
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      show w * (n : C) * w⁻¹ ∈ Z
      rw [hZc _ hn w, mul_inv_cancel_right]; exact hn)
    (by
      intro r hr
      rw [Subgroup.mem_subgroupOf]
      apply hfix r r.2
      have := congrArg Subtype.val hr
      simp only [MulAut.conjNormal_apply] at this
      show (r : C) * w = w * r
      have h2 : w * (r : C) * w⁻¹ = r := this
      exact (mul_inv_eq_iff_eq_mul.1 h2).symm)
  intro r hr
  have := key.1 ⟨r, hr⟩
  rw [Subgroup.mem_subgroupOf] at this
  simpa [MulAut.conjNormal_apply, hwi] using this

/-- Local part of 7S-7: a `7'`-element `x` of `C(z)` has a `C(z)`-conjugate commuting with `w`. -/
theorem sevenB_local {G : Type*} [Group G] [Finite G] (z w : G)
    (hz : orderOf z = 7) (hw : orderOf w = 2) (hwz : w * z = z * w)
    (hCR : ∀ x : Subgroup.centralizer ({z} : Set G),
      (∀ r ∈ CFSG.pCore 7 (Subgroup.centralizer ({z} : Set G)), x * r = r * x) →
        x ∈ CFSG.pCore 7 (Subgroup.centralizer ({z} : Set G)))
    (hfix : ∀ r ∈ CFSG.pCore 7 (Subgroup.centralizer ({z} : Set G)),
      (r : G) * w = w * r → (r : G) ∈ Subgroup.zpowers z)
    (x : G) (hxz : z * x = x * z) (hx : ¬ 7 ∣ orderOf x) :
    ∃ s : G, s * z = z * s ∧ w * (s * x * s⁻¹) = (s * x * s⁻¹) * w := by
  classical
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  set C := Subgroup.centralizer ({z} : Set G) with hC
  have hmem : ∀ c : G, c ∈ C ↔ z * c = c * z := fun c => by
    rw [hC, Subgroup.mem_centralizer_iff]; simp
  have hzC : z ∈ C := (hmem z).2 rfl
  have hwC : w ∈ C := (hmem w).2 hwz.symm
  have hxC : x ∈ C := (hmem x).2 hxz
  let zC : C := ⟨z, hzC⟩
  let wC : C := ⟨w, hwC⟩
  let xC : C := ⟨x, hxC⟩
  have hzCo : orderOf zC = 7 := by rw [← hz]; exact Subgroup.orderOf_mk _ _
  have hwC2 : wC * wC = 1 := by
    apply Subtype.ext
    show w * w = 1
    rw [← sq]; exact orderOf_dvd_iff_pow_eq_one.mp hw.dvd
  have hxCo : orderOf xC = orderOf x := Subgroup.orderOf_mk _ _
  let Z : Subgroup C := Subgroup.zpowers zC
  have hZc : ∀ u ∈ Z, ∀ c : C, c * u = u * c := by
    intro u hu c
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
    have : Commute c zC := by
      apply Subtype.ext
      exact ((hmem c.1).1 c.2).symm
    exact (this.zpow_right k).eq
  have hZp : ∀ u ∈ Z, u ^ 7 = 1 := by
    intro u hu
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hzCo, pow_orderOf_eq_one,
      one_zpow]
  haveI hZn : Z.Normal := ⟨fun u hu g => by
    rw [hZc u hu g, mul_inv_cancel_right]; exact hu⟩
  have hZR : Z ≤ CFSG.pCore 7 C := by
    refine le_sSup ⟨hZn, ?_⟩
    refine IsPGroup.of_card (n := 1) ?_
    rw [pow_one]
    show Nat.card (Subgroup.zpowers zC) = 7
    rw [Nat.card_zpowers, hzCo]
  haveI : (CFSG.pCore 7 C).Normal := CFSG.pCore_normal
  have hZodd : Odd (Nat.card Z) := by
    show Odd (Nat.card (Subgroup.zpowers zC))
    rw [Nat.card_zpowers, hzCo]; decide
  have hfix' : ∀ r ∈ CFSG.pCore 7 C, r * wC = wC * r → r ∈ Z := by
    intro r hr hrw
    have h1 := hfix r hr (congrArg Subtype.val hrw)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h1
    exact Subgroup.mem_zpowers_iff.2 ⟨k, Subtype.ext (by simpa using hk)⟩
  have hwinv := winv_of_small_fix (CFSG.pCore 7 C) Z hZR hZc hZodd wC hwC2 hfix'
  have hcomm := conj_comm_mod_pCore hCR Z hZc hZp wC hwC2 hwinv
  have hxo : ¬ 7 ∣ orderOf xC := by rw [hxCo]; exact hx
  obtain ⟨s, hs, hsc⟩ := exists_conj_commute_of_coprime (p := 7) (by norm_num) (CFSG.pCore 7 C)
    CFSG.pCore_isPGroup hwC2 hcomm hxo
  refine ⟨(s : G), ((hmem _).1 s.2).symm, ?_⟩
  have := congrArg Subtype.val hsc.eq
  simpa using this

/-- **7S-7 (generic form).** Let `z` have order 7, `w` be an involution commuting with `z`, and
`R = O₇(C(z))` satisfy `C_C(R) ≤ R` and `C_R(w) ≤ ⟨z⟩` (7S-6).  Then every `g` with `7 ∥ o(g)` and
`g^{o/7}` conjugate to `z` commutes with some involution. -/
theorem exists_involution_commute_of_sevenB_generic {G : Type*} [Group G] [Finite G] (z w : G)
    (hz : orderOf z = 7) (hw : orderOf w = 2) (hwz : w * z = z * w)
    (hCR : ∀ x : Subgroup.centralizer ({z} : Set G),
      (∀ r ∈ CFSG.pCore 7 (Subgroup.centralizer ({z} : Set G)), x * r = r * x) →
        x ∈ CFSG.pCore 7 (Subgroup.centralizer ({z} : Set G)))
    (hfix : ∀ r ∈ CFSG.pCore 7 (Subgroup.centralizer ({z} : Set G)),
      (r : G) * w = w * r → (r : G) ∈ Subgroup.zpowers z)
    (g : G) (h7 : 7 ∣ orderOf g) (h49 : ¬ 49 ∣ orderOf g)
    (hg : IsConj (g ^ (orderOf g / 7)) z) :
    ∃ w' : G, orderOf w' = 2 ∧ w' * g = g * w' := by
  obtain ⟨m, hm⟩ := h7
  have hm7 : ¬ 7 ∣ m := fun ⟨k, hk⟩ => h49 ⟨k, by rw [hm, hk]; ring⟩
  have hdiv : orderOf g / 7 = m := by rw [hm]; omega
  rw [hdiv, isConj_iff] at hg
  obtain ⟨a, ha⟩ := hg
  set h := a * g * a⁻¹ with hh
  have hhm : h ^ m = z := by
    rw [hh, conj_pow]; exact ha
  have hoh : orderOf h = 7 * m := by
    rw [hh, ← MulAut.conj_apply (G := G), MulEquiv.orderOf_eq]; exact hm
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := orderOf_pos g; omega
    · exact h0
  have hcop : Nat.gcd 7 m = 1 := (Nat.Prime.coprime_iff_not_dvd (by decide)).2 hm7
  have hAB : (7 : ℤ) * Nat.gcdA 7 m + (m : ℤ) * Nat.gcdB 7 m = 1 := by
    have := Nat.gcd_eq_gcd_ab 7 m
    rw [hcop] at this; exact_mod_cast this.symm
  set A := Nat.gcdA 7 m
  set B := Nat.gcdB 7 m
  -- decompose h = x * Y with Y = z^B
  set x := h ^ (A * 7) with hx
  have hY : h ^ ((m : ℤ) * B) = z ^ B := by
    rw [zpow_mul, zpow_natCast, hhm]
  have hdec : h = x * z ^ B := by
    rw [← hY, hx, ← zpow_add, show A * 7 + (m : ℤ) * B = 1 by linarith, zpow_one]
  have hxz : z * x = x * z := by
    have c := ((Commute.refl h).pow_left m).zpow_right (A * 7)
    rw [hhm] at c; exact c.eq
  have hx1 : x ^ m = 1 := by
    rw [hx, ← zpow_natCast, ← zpow_mul,
      show A * 7 * (m : ℤ) = ((7 * m : ℕ) : ℤ) * A by push_cast; ring,
      zpow_mul, zpow_natCast, ← hoh, pow_orderOf_eq_one, one_zpow]
  have hx7 : ¬ 7 ∣ orderOf x := fun hd => hm7 (hd.trans (orderOf_dvd_of_pow_eq_one hx1))
  obtain ⟨s, hsz, hsw⟩ := sevenB_local z w hz hw hwz hCR hfix x hxz hx7
  have hsB : s * z ^ B = z ^ B * s := (Commute.zpow_right (show Commute s z from hsz) B).eq
  have hwB : w * z ^ B = z ^ B * w := (Commute.zpow_right (show Commute w z from hwz) B).eq
  generalize z ^ B = u at hsB hwB hdec
  have hconj : s * h * s⁻¹ = (s * x * s⁻¹) * u := by
    rw [hdec]
    have : s * (x * u) * s⁻¹ = (s * x * s⁻¹) * (s * u * s⁻¹) := by group
    rw [this, hsB, mul_inv_cancel_right]
  have hwh : w * (s * h * s⁻¹) = (s * h * s⁻¹) * w := by
    rw [hconj]
    calc w * (s * x * s⁻¹ * u) = (w * (s * x * s⁻¹)) * u := by simp only [mul_assoc]
      _ = ((s * x * s⁻¹) * w) * u := by rw [hsw]
      _ = (s * x * s⁻¹) * (w * u) := by simp only [mul_assoc]
      _ = (s * x * s⁻¹) * (u * w) := by rw [hwB]
      _ = s * x * s⁻¹ * u * w := by simp only [mul_assoc]
  -- conjugate back
  set c := s * a with hc
  refine ⟨c⁻¹ * w * c, ?_, ?_⟩
  · have := MulEquiv.orderOf_eq (MulAut.conj c⁻¹) w
    simp only [MulAut.conj_apply, inv_inv] at this
    rw [this]; exact hw
  · have e : s * h * s⁻¹ = c * g * c⁻¹ := by rw [hh, hc]; group
    rw [e] at hwh
    calc c⁻¹ * w * c * g = c⁻¹ * (w * (c * g * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * g * c⁻¹) * w) * c := by rw [hwh]
      _ = g * (c⁻¹ * w * c) := by group

end CFSG.LeanEval.Ore
