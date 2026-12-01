module

public import LeanEval.Ore.Sporadic.M3B.KerQ.Main

/-!
# P11 (generic part): the Hall subgroup is trivial
-/

public section

namespace CFSG.LeanEval.Ore.M3B.KerQ

variable {H Γ : Type*} [Group H] [Finite H] [Group Γ]

theorem E_trivial (C : KerCtx H) (ρ : H →* Γ) (hK : C.K = ρ.ker) (E : Subgroup H) [hEn : E.Normal]
    (hEK : E ≤ C.K)
    (hE : ∀ c, c ∈ E ↔ c ∈ C.K ∧ (∀ q ∈ C.Q, c * q = q * c) ∧ Nat.Coprime (orderOf c) 3)
    (hdec : ∀ k ∈ C.K, ∃ q ∈ C.Q, ∃ e ∈ E, k = q * e)
    (z : H) (hz2 : z * z = 1)
    (hlift : ∀ g ∈ ρ.range, ∃ c : H, c * z = z * c ∧ ρ c = g)
    (hP13 : Nat.card (Subgroup.centralizer ({z} : Set H)) ≤ 3 * Nat.card ρ.range)
    (hZnt : ∃ z0 ∈ C.Z, z0 ≠ 1)
    (m1 : ρ.range) (hm1 : (m1 : Γ) = ρ z)
    (hNormal3 : ∀ N : Subgroup ρ.range, N.Normal → m1 ∉ N → ¬ 3 ∣ Nat.card N)
    (hRcard : 3 ^ 7 ∣ Nat.card ρ.range) (hEdiv : Nat.card E ∣ N0) :
    ∀ e ∈ E, e = 1 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨e0, he0E, he01⟩ := hcon
  obtain ⟨hinvz, hcomm⟩ := E_inverted C ρ hK E hEK hE z hz2 hlift hP13 hZnt
  have hz1 : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz2
  have hfixE : ∀ x ∈ E, z * x * z⁻¹ = x → x = 1 := fun x hx hzx =>
    fixed_trivial C ρ hK z hlift hP13 hZnt x (hEK hx) ((hE x).1 hx).2.2 (by
      calc x * z = (z * x * z⁻¹) * z := by rw [hzx]
        _ = z * x := by group)
  have ho1 : orderOf e0 ≠ 1 := fun h => he01 (orderOf_eq_one_iff.1 h)
  set p := (orderOf e0).minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime ho1
  have hpd : p ∣ orderOf e0 := Nat.minFac_dvd _
  have hcop3 := ((hE e0).1 he0E).2.2
  have hp3 : p ≠ 3 := by
    intro h
    have h3 : 3 ∣ orderOf e0 := h ▸ hpd
    have := Nat.dvd_gcd h3 (dvd_refl 3)
    rw [hcop3] at this
    exact absurd (Nat.dvd_one.1 this) (by norm_num)
  have hp2 : p ≠ 2 := by
    intro h2
    have h2d : 2 ∣ orderOf e0 := h2 ▸ hpd
    obtain ⟨c, hc⟩ := h2d
    have hcpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc; exact absurd hc (orderOf_pos e0).ne'
      · exact h
    set v := e0 ^ c with hv
    have hvE : v ∈ E := E.pow_mem he0E c
    have hv2 : v * v = 1 := by
      rw [hv, ← pow_add]
      have : c + c = orderOf e0 := by omega
      rw [this, pow_orderOf_eq_one]
    have hv1 : v ≠ 1 := by
      refine pow_ne_one_of_lt_orderOf hcpos.ne' ?_
      omega
    have hvi : v⁻¹ = v := inv_eq_of_mul_eq_one_right hv2
    apply hv1
    refine hfixE v hvE ?_
    rw [hinvz v hvE, hvi]
  obtain ⟨j, m, hm, hjm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos e0).ne' p hp.one_lt.ne'
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, pow_zero, one_mul] at hjm
      exact absurd (hjm ▸ hpd) hm
    · exact h
  set a0 := e0 ^ m with ha0
  have ha0E : a0 ∈ E := E.pow_mem he0E m
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hjm; exact absurd hjm (orderOf_pos e0).ne'
    · exact h
  have ha0ord : orderOf a0 = p ^ j := by
    rw [ha0, orderOf_pow_of_dvd hmpos.ne' (by rw [hjm]; exact dvd_mul_left _ _)]
    rw [hjm]; exact Nat.mul_div_cancel _ hmpos
  have ha0p : a0 ^ (p ^ j) = 1 := by rw [← ha0ord]; exact pow_orderOf_eq_one a0
  have ha01 : a0 ≠ 1 := by
    intro h
    rw [h, orderOf_one] at ha0ord
    have : p ≤ p ^ j := Nat.le_self_pow (by omega) p
    have := hp.two_le
    omega
  -- the p-part A
  let A : Subgroup H := pPart E hcomm hEn p
  have hAmem : ∀ x, x ∈ A ↔ x ∈ E ∧ ∃ k : ℕ, x ^ (p ^ k) = 1 := fun x => Iff.rfl
  have hAn : A.Normal := ⟨fun x hx g => by
    obtain ⟨hxE, k, hk⟩ := (hAmem x).1 hx
    refine (hAmem _).2 ⟨hEn.conj_mem x hxE g, k, ?_⟩
    rw [conj_pow, hk]; group⟩
  have ha0A : a0 ∈ A := (hAmem a0).2 ⟨ha0E, j, ha0p⟩
  letI : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun x y => Subtype.ext (hcomm x ((hAmem x).1 x.2).1 y ((hAmem y).1 y.2).1) }
  let ψ : H →* MulAut A := MulAut.conjNormal
  have hψ : ∀ g : H, ∀ a : A, ((ψ g a : A) : H) = g * a * g⁻¹ := fun g a => rfl
  have hKker : C.K ≤ ψ.ker := by
    intro k hk
    obtain ⟨q, hq, e, he, rfl⟩ := hdec k hk
    rw [MonoidHom.mem_ker]
    ext a
    rw [hψ]
    have haE := ((hAmem a).1 a.2).1
    have h1 : (a : H) * q = q * a := ((hE a).1 haE).2.1 q hq
    have h2 : (e : H) * a = a * e := hcomm e he a haE
    show q * e * a * (q * e)⁻¹ = a
    calc q * e * a * (q * e)⁻¹ = q * (e * a) * e⁻¹ * q⁻¹ := by group
      _ = q * (a * e) * e⁻¹ * q⁻¹ := by rw [h2]
      _ = q * a * q⁻¹ := by group
      _ = a := by rw [← h1]; group
  have hzker : z ∉ ψ.ker := by
    intro hz
    rw [MonoidHom.mem_ker] at hz
    have := congrArg (fun f : MulAut A => ((f ⟨a0, ha0A⟩ : A) : H)) hz
    simp only [hψ, MulAut.one_apply] at this
    have h1 : z * a0 * z⁻¹ = a0⁻¹ := hinvz a0 ha0E
    rw [h1] at this
    have h2 : a0 * a0 = 1 := by
      calc a0 * a0 = a0 * a0⁻¹⁻¹ := by rw [inv_inv]
        _ = 1 := by rw [this, mul_inv_cancel]
    have h3 : a0 ^ 2 = 1 := by rw [pow_two]; exact h2
    have h4 : p ^ j ∣ 2 := by rw [← ha0ord]; exact orderOf_dvd_of_pow_eq_one h3
    have h5 : p ∣ 2 := (dvd_pow_self p (by omega)).trans h4
    have h6 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h5
    have := hp.two_le
    omega
  have hKker' : ρ.rangeRestrict.ker ≤ ψ.ker := by
    intro x hx
    apply hKker
    rw [hK]
    simpa [MonoidHom.mem_ker, Subtype.ext_iff] using hx
  have hN3 : ¬ 3 ∣ Nat.card (ψ.ker.map ρ.rangeRestrict) := by
    haveI : (ψ.ker.map ρ.rangeRestrict).Normal := Subgroup.Normal.map inferInstance _ ρ.rangeRestrict_surjective
    refine hNormal3 _ inferInstance ?_
    rintro ⟨n, hn, hnm⟩
    apply hzker
    have h1 : ρ n = ρ z := by
      have := congrArg Subtype.val hnm
      simpa [hm1] using this
    have h2 : n⁻¹ * z ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h1, inv_mul_cancel]
    have h3 : n⁻¹ * z ∈ ψ.ker := hKker (hK ▸ h2)
    simpa using ψ.ker.mul_mem hn h3
  have hidx : (ψ.ker.map ρ.rangeRestrict).index = Nat.card ψ.range := by
    rw [← Subgroup.index_comap_of_surjective _ ρ.rangeRestrict_surjective,
      Subgroup.comap_map_eq, sup_eq_left.2 hKker', Subgroup.index_ker]
  have h37 : 3 ^ 7 ∣ Nat.card ψ.range := by
    have hm := Subgroup.card_mul_index (ψ.ker.map ρ.rangeRestrict)
    rw [hidx] at hm
    rw [← hm] at hRcard
    exact (Nat.Coprime.pow_left 7 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hN3)).dvd_of_dvd_mul_left hRcard
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime 3
    h37
  let T : Subgroup (MulAut A) := S.map ψ.range.subtype
  have hTcard : Nat.card T = 3 ^ 7 := by
    rw [Subgroup.card_map_of_injective Subtype.val_injective]; exact hS
  have hT3 : ∀ σ ∈ T, ∃ j : ℕ, σ ^ (3 ^ j) = 1 := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨7, ?_⟩
    have h1 : (⟨s, hs⟩ : S) ^ Nat.card S = 1 := pow_card_eq_one'
    rw [hS] at h1
    have h2 := congrArg (fun x : S => ((x : ψ.range) : MulAut A)) h1
    simpa using h2
  have hpg : ∀ a : A, ∃ k : ℕ, a ^ (p ^ k) = 1 := fun a => by
    obtain ⟨-, k, hk⟩ := (hAmem a).1 a.2
    exact ⟨k, Subtype.ext hk⟩
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hpr, hdvd⟩ := emb_dvd (A := A) p hp3 hpg T hT3
  rw [hTcard] at hdvd
  have hAE : Nat.card A ∣ Nat.card E :=
    Subgroup.card_dvd_of_le (fun x hx => ((hAmem x).1 hx).1)
  have hpN : p ^ r ∣ N0 := hpr.trans (hAE.trans hEdiv)
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp at hdvd
  · exact no_gl p r hp hp2 hp3 hr hpN hdvd

end CFSG.LeanEval.Ore.M3B.KerQ
