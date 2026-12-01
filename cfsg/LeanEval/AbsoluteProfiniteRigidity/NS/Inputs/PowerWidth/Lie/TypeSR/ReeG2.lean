module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Lie.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.PowerWidth.Num
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.G2Decomp
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.G2Block

/-!
# Ree groups `²G₂`: bounded `q`-power width (helper for `pw-lie-sr`)

`²G₂ = (P)^g · P`, `P = U U^n U U^n U` (`g2_decomp`). The torus element `H(s)` acts on the
coordinates of `U` by `(s^{2θ-1}, s^{1-θ}, s^θ)`, `θ = 3^a`; for `s` of order `e > 2` dividing
`3θ²-1` all three characters are `≠ 1` (the gcds with `3θ²-1` are `1, ≤2, 1`), so `H(s)` is fixed-point
free on `U` and `fpf_surj` gives width 2 on `U`.
-/

public noncomputable section

namespace NikolovSegal.PowerWidth

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  NikolovSegal.Quasisimple.LargeField.SR CFSG.Walter.Ree.Model

theorem g2_dvd_one_of_2θ (a e : ℕ) (h1 : e ∣ 2 * 3 ^ a - 1) (h2 : e ∣ 3 ^ (2 * a + 1) - 1) :
    e = 1 := by
  obtain ⟨y, hy⟩ : ∃ y, 3 ^ a = y + 1 := ⟨3 ^ a - 1, by have := Nat.one_le_pow a 3 (by norm_num); omega⟩
  have hQ : 3 ^ (2 * a + 1) = 3 * ((y + 1) * (y + 1)) := by
    rw [pow_succ, mul_comm 2 a, pow_mul, sq, ← hy]; ring
  obtain ⟨P, hP⟩ : ∃ P, P + 1 = 3 ^ (2 * a + 1) := ⟨3 ^ (2 * a + 1) - 1, by
    have := Nat.one_le_pow (2 * a + 1) 3 (by norm_num); omega⟩
  have hP' : 3 ^ (2 * a + 1) - 1 = P := by omega
  have hx : 2 * 3 ^ a - 1 = 2 * y + 1 := by omega
  rw [hP'] at h2; rw [hx] at h1
  have key : 3 * (2 * y + 1) * (2 * y + 3) = 4 * P + 1 := by nlinarith [hP, hQ]
  have d1 : e ∣ 3 * (2 * y + 1) * (2 * y + 3) := Dvd.dvd.mul_right (Dvd.dvd.mul_left h1 3) _
  rw [key] at d1
  exact Nat.dvd_one.1 ((Nat.dvd_add_right (Dvd.dvd.mul_left h2 4)).1 d1)

theorem g2_dvd_two_of_θ_sub (a e : ℕ) (h1 : e ∣ 3 ^ a - 1) (h2 : e ∣ 3 ^ (2 * a + 1) - 1) :
    e ∣ 2 := by
  obtain ⟨y, hy⟩ : ∃ y, 3 ^ a = y + 1 := ⟨3 ^ a - 1, by have := Nat.one_le_pow a 3 (by norm_num); omega⟩
  have hQ : 3 ^ (2 * a + 1) = 3 * ((y + 1) * (y + 1)) := by
    rw [pow_succ, mul_comm 2 a, pow_mul, sq, ← hy]; ring
  obtain ⟨P, hP⟩ : ∃ P, P + 1 = 3 ^ (2 * a + 1) := ⟨3 ^ (2 * a + 1) - 1, by
    have := Nat.one_le_pow (2 * a + 1) 3 (by norm_num); omega⟩
  have hP' : 3 ^ (2 * a + 1) - 1 = P := by omega
  have hx : 3 ^ a - 1 = y := by omega
  rw [hP'] at h2; rw [hx] at h1
  have key : P = 3 * y * (y + 2) + 2 := by nlinarith [hP, hQ]
  have d1 : e ∣ 3 * y * (y + 2) := Dvd.dvd.mul_right (Dvd.dvd.mul_left h1 3) _
  rw [key] at h2
  exact (Nat.dvd_add_right d1).1 h2

theorem g2_dvd_one_of_θ (a e : ℕ) (h1 : e ∣ 3 ^ a) (h2 : e ∣ 3 ^ (2 * a + 1) - 1) : e = 1 := by
  obtain ⟨P, hP⟩ : ∃ P, P + 1 = 3 ^ (2 * a + 1) := ⟨3 ^ (2 * a + 1) - 1, by
    have := Nat.one_le_pow (2 * a + 1) 3 (by norm_num); omega⟩
  have hP' : 3 ^ (2 * a + 1) - 1 = P := by omega
  rw [hP'] at h2
  have : e ∣ P + 1 := by
    have e3 : 3 ^ (2 * a + 1) = 3 ^ a * 3 ^ a * 3 := by rw [two_mul, pow_succ, pow_add]
    rw [hP, e3]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h1 _) _
  exact Nat.dvd_one.1 ((Nat.dvd_add_right h2).1 this)

section G2

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.G2.prime]
  (hK : Nat.card K = 3 ^ (2 * a + 1))

/-- `U` as a subgroup. -/
def N0sub : Subgroup (ReeTag.G2.reeGamma K a) where
  carrier := N0 (a := a) hK
  mul_mem' := fun hx hy => N0_mul hK hx hy
  one_mem' := one_mem_N0 hK
  inv_mem' := by
    rintro _ ⟨t, b, c, rfl⟩
    rw [sU_inv]
    exact sU_mem_N0 hK _ _ _

theorem sH_conj_sU (s : Kˣ) (t b c : K) :
    sH (a := a) hK s * sU hK t b c * (sH (a := a) hK s)⁻¹ =
      sU hK (chi0 a s * t) (chi2 a s * b) (chi3 a s * c) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_sH, coe_sU]
  exact ReeTag.smallReeTorusElt_conj_smallReeCoord hK s t b c

theorem sH_pow (s : Kˣ) (n : ℕ) : sH (a := a) hK s ^ n = sH hK (s ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    apply Subtype.ext
    rw [Subgroup.coe_one, coe_sH]
    exact smallReeH_one.symm
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    apply Subtype.ext
    rw [Subgroup.coe_mul, coe_sH, coe_sH, coe_sH]
    exact (smallReeH_mul _ _).symm

theorem g2_N0_isPowProd_odd {q : ℕ} (hq : ¬ 3 ∣ q) {x : ReeTag.G2.reeGamma K a} (hx : x ∈ N0 hK) :
    IsPowProd q 1 x := by
  have hcard : Nat.card (N0sub hK) = (3 ^ (2 * a + 1)) ^ 3 := by
    let f : K × K × K → N0sub (a := a) hK := fun p => ⟨sU hK p.1 p.2.1 p.2.2, sU_mem_N0 hK _ _ _⟩
    have hf : Function.Bijective f := by
      refine ⟨fun p p' h => ?_, fun ⟨y, hy⟩ => ?_⟩
      · have h' := congrArg (fun z : N0sub (a := a) hK => (z : ReeTag.G2.reeGamma K a)) h
        simp only [f] at h'
        obtain ⟨h1, h2, h3⟩ := sU_inj hK h'
        exact Prod.ext h1 (Prod.ext h2 h3)
      · obtain ⟨t, b, c, hy'⟩ := hy
        exact ⟨(t, b, c), Subtype.ext hy'.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_prod, hK]
    ring
  have h1 : orderOf (⟨x, hx⟩ : N0sub (a := a) hK) ∣ (3 ^ (2 * a + 1)) ^ 3 := hcard ▸ orderOf_dvd_natCard _
  have h2 : orderOf x ∣ 3 ^ ((2 * a + 1) * 3) := by
    have : orderOf x = orderOf (⟨x, hx⟩ : N0sub (a := a) hK) := (Subgroup.orderOf_mk x hx).symm
    rw [this, pow_mul]; exact h1
  exact isPowProd_one_of_pow_prime_pow (a := (2 * a + 1) * 3) Nat.prime_three hq
    (orderOf_dvd_iff_pow_eq_one.1 h2)

theorem g2_N0_isPowProd_two {q : ℕ} (hq : 0 < q) (hq3 : 3 ∣ q) :
    ∃ K₀ : ℕ, ∀ (a : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.G2.prime]
      (hK : Nat.card K = 3 ^ (2 * a + 1)), K₀ < Nat.card K →
        ∀ x ∈ N0 (a := a) hK, IsPowProd q 2 x := by
  obtain ⟨K₁, hK₁⟩ := exists_coprime_dvd_large q 2 hq
  refine ⟨K₁, fun a K _ _ _ hK hKc x hx => ?_⟩
  obtain ⟨e, hedvd, hecop, he2⟩ := hK₁ 3 (2 * a + 1) Nat.prime_three hq3 (by rw [← hK]; exact hKc)
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Nat.card Kˣ = 3 ^ (2 * a + 1) - 1 := by rw [Nat.card_units, hK]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hog : orderOf g = Nat.card Kˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨m, hm⟩ : e ∣ Nat.card Kˣ := hcard ▸ hedvd
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; have := Nat.card_pos (α := Kˣ); omega
    · exact h
  set s : Kˣ := g ^ m with hs
  have hol : orderOf s = e := by
    rw [hs, orderOf_pow_of_dvd hm0.ne' (by rw [hog, hm]; exact Dvd.intro_left _ rfl), hog, hm]
    rw [Nat.mul_div_cancel _ hm0]
  have hse : s ^ e = 1 := by rw [← hol]; exact pow_orderOf_eq_one s
  have hordt : Nat.Coprime (orderOf (sH (a := a) hK s)) q := by
    refine Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one ?_) hecop
    rw [sH_pow, hse]
    apply Subtype.ext
    rw [Subgroup.coe_one, coe_sH]
    exact smallReeH_one
  have hfin : Finite (ReeTag.G2.reeGamma K a) := inferInstance
  have hc0 : chi0 a s ≠ 1 := by
    intro h
    have h1 : s ^ (2 * 3 ^ a - 1) = 1 := Units.val_eq_one.1 h
    have := orderOf_dvd_of_pow_eq_one h1
    rw [hol] at this
    have := g2_dvd_one_of_2θ a e this hedvd
    omega
  have hc2 : chi2 a s ≠ 1 := by
    intro h
    have h1 : s ^ (1 - (3 ^ a : ℤ)) = 1 := Units.val_eq_one.1 h
    have h2 := orderOf_dvd_iff_zpow_eq_one.2 h1
    rw [hol] at h2
    have hle : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
    have h3 : (e : ℤ) ∣ ((3 ^ a - 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hle]
      have := dvd_neg.2 h2
      simpa using this
    have h4 := g2_dvd_two_of_θ_sub a e (Int.natCast_dvd_natCast.1 h3) hedvd
    have := Nat.le_of_dvd (by norm_num) h4
    omega
  have hc3 : chi3 a s ≠ 1 := by
    intro h
    have h1 : s ^ 3 ^ a = 1 := by
      apply Units.ext
      simpa [chi3] using h
    have := orderOf_dvd_of_pow_eq_one h1
    rw [hol] at this
    have := g2_dvd_one_of_θ a e this hedvd
    omega
  have key := isPowProd_two_of_fpf (q := q) (N0sub (a := a) hK) (sH hK s) hordt
    (fun v hv => by
      obtain ⟨t', b', c', rfl⟩ := hv
      rw [sH_conj_sU]
      exact sU_mem_N0 hK _ _ _)
    (fun v hv hcomm => by
      obtain ⟨t', b', c', rfl⟩ := hv
      have h1 : sH (a := a) hK s * sU hK t' b' c' * (sH hK s)⁻¹ = sU hK t' b' c' := by
        rw [hcomm]; group
      rw [sH_conj_sU] at h1
      obtain ⟨e1, e2, e3⟩ := sU_inj hK h1
      have z : ∀ (c x : K), c ≠ 1 → c * x = x → x = 0 := fun c x hc h => by
        by_contra hne
        exact hc (mul_right_cancel₀ hne (h.trans (one_mul x).symm))
      rw [z _ _ hc0 e1, z _ _ hc2 e2, z _ _ hc3 e3, sU_zero])
    hx
  exact key

theorem g2_P5_isPowProd {q : ℕ} (hN : ∀ x ∈ N0 (a := a) hK, IsPowProd q 2 x)
    {w₀ : WeylGroup ReeTag.G2.tag}
    (hw₀ : ∀ w, (coxeterSystem ReeTag.G2.tag).length w ≤ (coxeterSystem ReeTag.G2.tag).length w₀)
    {p : ReeTag.G2.reeGamma K a} (hp : p ∈ P5 hK hw₀) : IsPowProd q (2 + 2 + 2 + 2 + 2) p := by
  obtain ⟨x₁, h1, y₂, h2, x₃, h3, y₄, h4, x₅, h5, rfl⟩ := hp
  have hU : ∀ y ∈ Un hK hw₀, IsPowProd q 2 y := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hN z hz).conj (nG hw₀)
  exact ((((hN _ h1).mul (hU _ h2)).mul (hN _ h3)).mul (hU _ h4)).mul (hN _ h5)

theorem g2_powWidth_of_N0 {q : ℕ} (hN : ∀ x ∈ N0 (a := a) hK, IsPowProd q 2 x) :
    PowWidthLE (ReeTag.G2.reeGamma K a) q ((2 + 2 + 2 + 2 + 2) + (2 + 2 + 2 + 2 + 2)) := by
  obtain ⟨w₀, hw₀, -⟩ := weyl_longest_element ReeTag.G2.tag
  obtain ⟨g, hg⟩ := g2_decomp hK hw₀
  intro x
  obtain ⟨w, ⟨p', hp', rfl⟩, p, hp, rfl⟩ := hg x
  exact ((g2_P5_isPowProd hK hN hw₀ hp').conj g).mul (g2_P5_isPowProd hK hN hw₀ hp)

end G2

theorem reeG2_powWidth (q : ℕ) (hq : 0 < q) :
    ∃ N K₀ : ℕ, ∀ (a : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.G2.prime]
      (hK : Nat.card K = 3 ^ (2 * a + 1)), K₀ < Nat.card K →
        PowWidthLE (ReeTag.G2.reeGamma K a) q N := by
  by_cases hq3 : 3 ∣ q
  · obtain ⟨K₀, h⟩ := g2_N0_isPowProd_two hq hq3
    exact ⟨_, K₀, fun a K _ _ _ hK hKc => g2_powWidth_of_N0 hK (h a K hK hKc)⟩
  · exact ⟨_, 0, fun a K _ _ _ hK _ =>
      g2_powWidth_of_N0 hK (fun x hx => (g2_N0_isPowProd_odd hK hq3 hx).mono (by norm_num))⟩

end NikolovSegal.PowerWidth
