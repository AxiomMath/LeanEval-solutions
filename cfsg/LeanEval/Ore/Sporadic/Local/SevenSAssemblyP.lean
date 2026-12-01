module

public import LeanEval.Ore.Sporadic.Local.SevenS
public import LeanEval.Ore.Sporadic.Local.SevenSPCore
public import LeanEval.Ore.Sporadic.Local.Coprime
public import Mathlib.Data.Int.GCD
public import LeanEval.Ore.Sporadic.Local.SevenSAssembly

/-!
# 7S assembly for a general odd prime `p`

Prime-generic versions of `SevenSAssembly`: `pLocal`, `pLocal_winv` and
`exists_involution_commute_of_pRoot_of_local`, `…_generic`, `…_winv`: if `p` is odd, `z` has order
`p`, `w` is an involution commuting with `z`, `C_C(R) ≤ R` for `R = O_p(C(z))` and either
`C_R(w) ≤ ⟨z⟩` or `w` inverts `R / ⟨z⟩`, then every `g` with `p ∥ o(g)` and `g^{o/p} ~ z` commutes
with an involution.
-/

public section

namespace CFSG.LeanEval.Ore

/-- Local part of 7S-7: a `p'`-element `x` of `C(z)` has a `C(z)`-conjugate commuting with `w`. -/
theorem pLocal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (z w : G)
    (hz : orderOf z = p) (hw : orderOf w = 2) (hwz : w * z = z * w)
    (hCR : ∀ x : Subgroup.centralizer ({z} : Set G),
      (∀ r ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)), x * r = r * x) →
        x ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)))
    (hfix : ∀ r ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)),
      (r : G) * w = w * r → (r : G) ∈ Subgroup.zpowers z)
    (x : G) (hxz : z * x = x * z) (hx : ¬ p ∣ orderOf x) :
    ∃ s : G, s * z = z * s ∧ w * (s * x * s⁻¹) = (s * x * s⁻¹) * w := by
  classical
  set C := Subgroup.centralizer ({z} : Set G) with hC
  have hmem : ∀ c : G, c ∈ C ↔ z * c = c * z := fun c => by
    rw [hC, Subgroup.mem_centralizer_iff]; simp
  have hzC : z ∈ C := (hmem z).2 rfl
  have hwC : w ∈ C := (hmem w).2 hwz.symm
  have hxC : x ∈ C := (hmem x).2 hxz
  let zC : C := ⟨z, hzC⟩
  let wC : C := ⟨w, hwC⟩
  let xC : C := ⟨x, hxC⟩
  have hzCo : orderOf zC = p := by rw [← hz]; exact Subgroup.orderOf_mk _ _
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
  have hZp : ∀ u ∈ Z, u ^ p = 1 := by
    intro u hu
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hzCo, pow_orderOf_eq_one,
      one_zpow]
  haveI hZn : Z.Normal := ⟨fun u hu g => by
    rw [hZc u hu g, mul_inv_cancel_right]; exact hu⟩
  have hZR : Z ≤ CFSG.pCore p C := by
    refine le_sSup ⟨hZn, ?_⟩
    refine IsPGroup.of_card (n := 1) ?_
    rw [pow_one]
    show Nat.card (Subgroup.zpowers zC) = p
    rw [Nat.card_zpowers, hzCo]
  haveI : (CFSG.pCore p C).Normal := CFSG.pCore_normal
  have hZodd : Odd (Nat.card Z) := by
    show Odd (Nat.card (Subgroup.zpowers zC))
    rw [Nat.card_zpowers, hzCo]; exact (Fact.out : p.Prime).odd_of_ne_two hp2
  have hfix' : ∀ r ∈ CFSG.pCore p C, r * wC = wC * r → r ∈ Z := by
    intro r hr hrw
    have h1 := hfix r hr (congrArg Subtype.val hrw)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h1
    exact Subgroup.mem_zpowers_iff.2 ⟨k, Subtype.ext (by simpa using hk)⟩
  have hwinv := winv_of_small_fix (CFSG.pCore p C) Z hZR hZc hZodd wC hwC2 hfix'
  have hcomm := conj_comm_mod_pCore hCR Z hZc hZp wC hwC2 hwinv
  have hxo : ¬ p ∣ orderOf xC := by rw [hxCo]; exact hx
  obtain ⟨s, hs, hsc⟩ := exists_conj_commute_of_coprime (p := p) hp2 (CFSG.pCore p C)
    CFSG.pCore_isPGroup hwC2 hcomm hxo
  refine ⟨(s : G), ((hmem _).1 s.2).symm, ?_⟩
  have := congrArg Subtype.val hsc.eq
  simpa using this

/-- Variant of `pLocal` with the inversion property of `w` on `R ⧸ ⟨z⟩` given directly. -/
theorem pLocal_winv {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (z w : G)
    (hz : orderOf z = p) (hw : orderOf w = 2) (hwz : w * z = z * w)
    (hCR : ∀ x : Subgroup.centralizer ({z} : Set G),
      (∀ r ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)), x * r = r * x) →
        x ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)))
    (hwinvG : ∀ r ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)),
      w * (r : G) * w⁻¹ * (r : G) ∈ Subgroup.zpowers z)
    (x : G) (hxz : z * x = x * z) (hx : ¬ p ∣ orderOf x) :
    ∃ s : G, s * z = z * s ∧ w * (s * x * s⁻¹) = (s * x * s⁻¹) * w := by
  classical
  set C := Subgroup.centralizer ({z} : Set G) with hC
  have hmem : ∀ c : G, c ∈ C ↔ z * c = c * z := fun c => by
    rw [hC, Subgroup.mem_centralizer_iff]; simp
  have hzC : z ∈ C := (hmem z).2 rfl
  have hwC : w ∈ C := (hmem w).2 hwz.symm
  have hxC : x ∈ C := (hmem x).2 hxz
  let zC : C := ⟨z, hzC⟩
  let wC : C := ⟨w, hwC⟩
  let xC : C := ⟨x, hxC⟩
  have hzCo : orderOf zC = p := by rw [← hz]; exact Subgroup.orderOf_mk _ _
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
  have hZp : ∀ u ∈ Z, u ^ p = 1 := by
    intro u hu
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hzCo, pow_orderOf_eq_one,
      one_zpow]
  haveI hZn : Z.Normal := ⟨fun u hu g => by
    rw [hZc u hu g, mul_inv_cancel_right]; exact hu⟩
  have hZR : Z ≤ CFSG.pCore p C := by
    refine le_sSup ⟨hZn, ?_⟩
    refine IsPGroup.of_card (n := 1) ?_
    rw [pow_one]
    show Nat.card (Subgroup.zpowers zC) = p
    rw [Nat.card_zpowers, hzCo]
  haveI : (CFSG.pCore p C).Normal := CFSG.pCore_normal
  have hZodd : Odd (Nat.card Z) := by
    show Odd (Nat.card (Subgroup.zpowers zC))
    rw [Nat.card_zpowers, hzCo]; exact (Fact.out : p.Prime).odd_of_ne_two hp2
  have hwinv : ∀ r ∈ CFSG.pCore p C, wC * r * wC⁻¹ * r ∈ Z := by
    intro r hr
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hwinvG r hr)
    exact Subgroup.mem_zpowers_iff.2 ⟨k, Subtype.ext (by simpa using hk)⟩
  have hcomm := conj_comm_mod_pCore hCR Z hZc hZp wC hwC2 hwinv
  have hxo : ¬ p ∣ orderOf xC := by rw [hxCo]; exact hx
  obtain ⟨s, hs, hsc⟩ := exists_conj_commute_of_coprime (p := p) hp2 (CFSG.pCore p C)
    CFSG.pCore_isPGroup hwC2 hcomm hxo
  refine ⟨(s : G), ((hmem _).1 s.2).symm, ?_⟩
  have := congrArg Subtype.val hsc.eq
  simpa using this


/-- **7S-7 (generic form).** Let `z` have order p, `w` be an involution commuting with `z`, and
`R = O_p(C(z))` satisfy `C_C(R) ≤ R` and `C_R(w) ≤ ⟨z⟩` (7S-6).  Then every `g` with `p ∥ o(g)` and
`g^{o/p}` conjugate to `z` commutes with some involution. -/
theorem exists_involution_commute_of_pRoot_of_local {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (z w : G)
    (hz : orderOf z = p) (hw : orderOf w = 2) (hwz : w * z = z * w)
    (hloc : ∀ x : G, z * x = x * z → ¬ p ∣ orderOf x →
      ∃ s : G, s * z = z * s ∧ w * (s * x * s⁻¹) = (s * x * s⁻¹) * w)
    (g : G) (h7 : p ∣ orderOf g) (h49 : ¬ p ^ 2 ∣ orderOf g)
    (hg : IsConj (g ^ (orderOf g / p)) z) :
    ∃ w' : G, orderOf w' = 2 ∧ w' * g = g * w' := by
  obtain ⟨m, hm⟩ := h7
  have hm7 : ¬ p ∣ m := fun ⟨k, hk⟩ => h49 ⟨k, by rw [hm, hk]; ring⟩
  have hdiv : orderOf g / p = m := by rw [hm]; exact Nat.mul_div_cancel_left m (Fact.out : p.Prime).pos
  rw [hdiv, isConj_iff] at hg
  obtain ⟨a, ha⟩ := hg
  set h := a * g * a⁻¹ with hh
  have hhm : h ^ m = z := by
    rw [hh, conj_pow]; exact ha
  have hoh : orderOf h = p * m := by
    rw [hh, ← MulAut.conj_apply (G := G), MulEquiv.orderOf_eq]; exact hm
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := orderOf_pos g; rw [hm, h0] at this; simp at this
    · exact h0
  have hcop : Nat.gcd p m = 1 := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm7
  have hAB : (p : ℤ) * Nat.gcdA p m + (m : ℤ) * Nat.gcdB p m = 1 := by
    have := Nat.gcd_eq_gcd_ab p m
    rw [hcop] at this; exact_mod_cast this.symm
  set A := Nat.gcdA p m
  set B := Nat.gcdB p m
  -- decompose h = x * Y with Y = z^B
  set x := h ^ (A * p) with hx
  have hY : h ^ ((m : ℤ) * B) = z ^ B := by
    rw [zpow_mul, zpow_natCast, hhm]
  have hdec : h = x * z ^ B := by
    rw [← hY, hx, ← zpow_add, show A * p + (m : ℤ) * B = 1 by linarith, zpow_one]
  have hxz : z * x = x * z := by
    have c := ((Commute.refl h).pow_left m).zpow_right (A * p)
    rw [hhm] at c; exact c.eq
  have hx1 : x ^ m = 1 := by
    rw [hx, ← zpow_natCast, ← zpow_mul,
      show A * p * (m : ℤ) = ((p * m : ℕ) : ℤ) * A by push_cast; ring,
      zpow_mul, zpow_natCast, ← hoh, pow_orderOf_eq_one, one_zpow]
  have hx7 : ¬ p ∣ orderOf x := fun hd => hm7 (hd.trans (orderOf_dvd_of_pow_eq_one hx1))
  obtain ⟨s, hsz, hsw⟩ := hloc x hxz hx7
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

/-- Every `g` with `p ∥ o(g)` and `g ^ (o/p)` conjugate to `z` commutes with an involution, assuming `C_C(R) ≤ R` and `C_R(w) ≤ ⟨z⟩` for `R = O_p(C(z))`. -/
theorem exists_involution_commute_of_pRoot_generic {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (z w : G)
    (hz : orderOf z = p) (hw : orderOf w = 2) (hwz : w * z = z * w)
    (hCR : ∀ x : Subgroup.centralizer ({z} : Set G),
      (∀ r ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)), x * r = r * x) →
        x ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)))
    (hfix : ∀ r ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)),
      (r : G) * w = w * r → (r : G) ∈ Subgroup.zpowers z)
    (g : G) (h7 : p ∣ orderOf g) (h49 : ¬ p ^ 2 ∣ orderOf g)
    (hg : IsConj (g ^ (orderOf g / p)) z) :
    ∃ w' : G, orderOf w' = 2 ∧ w' * g = g * w' :=
  exists_involution_commute_of_pRoot_of_local hp2 z w hz hw hwz
    (fun x hxz hx => pLocal hp2 z w hz hw hwz hCR hfix x hxz hx) g h7 h49 hg

/-- Variant with the inversion property of `w` on `R ⧸ ⟨z⟩` given directly. -/
theorem exists_involution_commute_of_pRoot_winv {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (z w : G)
    (hz : orderOf z = p) (hw : orderOf w = 2) (hwz : w * z = z * w)
    (hCR : ∀ x : Subgroup.centralizer ({z} : Set G),
      (∀ r ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)), x * r = r * x) →
        x ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)))
    (hwinvG : ∀ r ∈ CFSG.pCore p (Subgroup.centralizer ({z} : Set G)),
      w * (r : G) * w⁻¹ * (r : G) ∈ Subgroup.zpowers z)
    (g : G) (h7 : p ∣ orderOf g) (h49 : ¬ p ^ 2 ∣ orderOf g)
    (hg : IsConj (g ^ (orderOf g / p)) z) :
    ∃ w' : G, orderOf w' = 2 ∧ w' * g = g * w' :=
  exists_involution_commute_of_pRoot_of_local hp2 z w hz hw hwz
    (fun x hxz hx => pLocal_winv hp2 z w hz hw hwz hCR hwinvG x hxz hx) g h7 h49 hg

end CFSG.LeanEval.Ore
