module

public import LeanEval.Ore.Sporadic.M3B.KerQ.Basic

/-!
# P11 (generic part): the Hall 3'-subgroup `E₁` of `K = ker ρ`

`KerCtx`: `K ⊴ H` with a normal Sylow 3-subgroup `Q` of "class 2 with centre `Z`", acting trivially
modulo `Z`.  Then `K = Q ⋊ E₁` where `E₁` is the set of elements of `K` of order prime to 3; it
centralises `Q` and is normal in `H`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B.KerQ

structure KerCtx (H : Type*) [Group H] where
  K : Subgroup H
  Q : Subgroup H
  Z : Subgroup H
  a : ℕ
  hKn : K.Normal
  hQn : Q.Normal
  hQK : Q ≤ K
  hZQ : Z ≤ Q
  hZ3 : ∀ z ∈ Z, z ^ 3 = 1
  hZcent : ∀ z ∈ Z, ∀ h : H, z * h = h * z
  hZQ' : ∀ q ∈ Q, (∀ y ∈ Q, q * y = y * q) → q ∈ Z
  hKact : ∀ k ∈ K, ∀ q ∈ Q, k * q * k⁻¹ * q⁻¹ ∈ Z
  hQcard : Nat.card Q = 3 ^ a

variable {H : Type*} [Group H] [Finite H]

attribute [instance] KerCtx.hKn KerCtx.hQn

/-- the index of `Q` in `K` is prime to 3 -/
@[expose] def KerCtx.Fac (C : KerCtx H) : Prop := (Nat.card C.K).factorization 3 = C.a

theorem KerCtx.coprime (C : KerCtx H) (hF : C.Fac) :
    Nat.Coprime (Nat.card (C.Q.subgroupOf C.K)) (C.Q.subgroupOf C.K).index := by
  have h3 : Nat.card (C.Q.subgroupOf C.K) = 3 ^ C.a := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe C.hQK).toEquiv, C.hQcard]
  rw [h3]
  refine Nat.Coprime.pow_left _ ?_
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro hd
  have hmul := Subgroup.card_mul_index (C.Q.subgroupOf C.K)
  rw [h3] at hmul
  have hK : Nat.card C.K = 3 ^ C.a * (C.Q.subgroupOf C.K).index := hmul.symm
  have hne : (C.Q.subgroupOf C.K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hf : (Nat.card C.K).factorization 3 = C.a + (C.Q.subgroupOf C.K).index.factorization 3 := by
    rw [hK, Nat.factorization_mul (by positivity) hne, Finsupp.add_apply,
      Nat.prime_three.factorization_pow]
    simp
  have : 0 < (C.Q.subgroupOf C.K).index.factorization 3 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three hne hd
  unfold KerCtx.Fac at hF
  omega

theorem KerCtx.idx3 (C : KerCtx H) (hF : C.Fac) : ¬ 3 ∣ (C.Q.subgroupOf C.K).index := by
  intro hd
  have h3 : Nat.card (C.Q.subgroupOf C.K) = 3 ^ C.a := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe C.hQK).toEquiv, C.hQcard]
  have hmul := Subgroup.card_mul_index (C.Q.subgroupOf C.K)
  rw [h3] at hmul
  have hK : Nat.card C.K = 3 ^ C.a * (C.Q.subgroupOf C.K).index := hmul.symm
  have hne : (C.Q.subgroupOf C.K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hf : (Nat.card C.K).factorization 3 = C.a + (C.Q.subgroupOf C.K).index.factorization 3 := by
    rw [hK, Nat.factorization_mul (by positivity) hne, Finsupp.add_apply,
      Nat.prime_three.factorization_pow]
    simp
  have : 0 < (C.Q.subgroupOf C.K).index.factorization 3 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three hne hd
  unfold KerCtx.Fac at hF
  omega

theorem KerCtx.coprime' (C : KerCtx H) (hF : C.Fac) :
    Nat.Coprime (Nat.card (C.Q.subgroupOf C.K)) (C.Q.subgroupOf C.K).index := by
  have h3 : Nat.card (C.Q.subgroupOf C.K) = 3 ^ C.a := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe C.hQK).toEquiv, C.hQcard]
  rw [h3]
  exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (C.idx3 hF))

/-- the Hall 3'-subgroup of `K` -/
theorem KerCtx.exists_hall (C : KerCtx H) (hF : C.Fac) :
    ∃ E : Subgroup H, E ≤ C.K ∧ E.Normal ∧
      (∀ c, c ∈ E ↔ c ∈ C.K ∧ (∀ q ∈ C.Q, c * q = q * c) ∧ Nat.Coprime (orderOf c) 3) ∧
      (∀ x, x ∈ C.Q → x ∈ E → x = 1) ∧
      (∀ k ∈ C.K, ∃ q ∈ C.Q, ∃ e ∈ E, k = q * e) ∧
      Nat.card C.K = Nat.card C.Q * Nat.card E := by
  obtain ⟨E₀, hE₀⟩ := Subgroup.exists_right_complement'_of_coprime (C.coprime' hF)
  set E : Subgroup H := E₀.map C.K.subtype with hE
  have hEK : E ≤ C.K := by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  have hord : ∀ e ∈ E, Nat.Coprime (orderOf e) 3 := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : orderOf (C.K.subtype x) = orderOf x := Subgroup.orderOf_coe x
    rw [h1]
    have h2 : orderOf x ∣ Nat.card E₀ := Subgroup.orderOf_dvd_natCard E₀ hx
    rw [← hE₀.symm.index_eq_card] at h2
    exact Nat.Coprime.coprime_dvd_left h2
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (C.idx3 hF)).symm
  have hcen : ∀ e ∈ E, ∀ q ∈ C.Q, e * q = q * e := by
    intro e he q hq
    have hzfix : ∀ z ∈ C.Z, e * z * e⁻¹ = z := fun z hz => by
      rw [← C.hZcent z hz e]; group
    have h := triv_of_coprime e C.Z C.hZ3 C.hZcent hzfix (hord e he) q (C.hKact e (hEK he) q hq)
    calc e * q = (e * q * e⁻¹) * e := by group
      _ = q * e := by rw [h]
  have hdis : ∀ x, x ∈ C.Q → x ∈ E → x = 1 := by
    intro x hxQ hxE
    obtain ⟨y, hy, rfl⟩ := hxE
    have hyN : y ∈ C.Q.subgroupOf C.K := hxQ
    have := hE₀.disjoint.le_bot ⟨hyN, hy⟩
    rw [Subgroup.mem_bot] at this
    rw [this]; rfl
  have hdec : ∀ k ∈ C.K, ∃ q ∈ C.Q, ∃ e ∈ E, k = q * e := by
    intro k hk
    obtain ⟨⟨⟨n, hn⟩, ⟨e, he⟩⟩, h⟩ := hE₀.2 ⟨k, hk⟩
    refine ⟨n, hn, e, ⟨e, he, rfl⟩, ?_⟩
    have := congrArg Subtype.val h
    exact this.symm
  have hchar : ∀ c, c ∈ C.K → (∀ q ∈ C.Q, c * q = q * c) → Nat.Coprime (orderOf c) 3 → c ∈ E := by
    intro c hc hcQ hc3
    obtain ⟨q, hq, e, he, rfl⟩ := hdec c hc
    have hqc : ∀ y ∈ C.Q, q * y = y * q := by
      intro y hy
      have h1 := hcQ y hy
      have h2 := hcen e he y hy
      calc q * y = (q * e) * e⁻¹ * y := by group
        _ = (q * e) * (e⁻¹ * y) := by group
        _ = y * q := by
          have h3 : e⁻¹ * y = y * e⁻¹ := by
            calc e⁻¹ * y = e⁻¹ * y * e * e⁻¹ := by group
              _ = e⁻¹ * (y * e) * e⁻¹ := by group
              _ = e⁻¹ * (e * y) * e⁻¹ := by rw [h2]
              _ = y * e⁻¹ := by group
          rw [h3, ← mul_assoc, h1]; group
    have hqZ : q ∈ C.Z := C.hZQ' q hq hqc
    have hcomm : Commute q e := C.hZcent q hqZ e
    have hm := pow_orderOf_eq_one (q * e)
    rw [hcomm.mul_pow] at hm
    have hq' : q ^ orderOf (q * e) = (e ^ orderOf (q * e))⁻¹ := eq_inv_of_mul_eq_one_left hm
    have hqm : q ^ orderOf (q * e) = 1 :=
      hdis _ (Subgroup.pow_mem _ hq _) (by rw [hq']; exact E.inv_mem (E.pow_mem he _))
    have hq3 : q ^ 3 = 1 := C.hZ3 q hqZ
    have : q = 1 := by
      have := (pow_gcd_eq_one (a := q)).2 ⟨hqm, hq3⟩
      have hg : Nat.gcd (orderOf (q * e)) 3 = 1 := hc3
      rwa [hg, pow_one] at this
    rw [this, one_mul]; exact he
  have hcard : Nat.card C.K = Nat.card C.Q * Nat.card E := by
    have h1 := hE₀.card_mul
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe C.hQK).toEquiv] at h1
    have h2 : Nat.card E = Nat.card E₀ :=
      Nat.card_congr (Subgroup.equivMapOfInjective E₀ C.K.subtype Subtype.val_injective).symm.toEquiv
    rw [h2]; exact h1.symm
  refine ⟨E, hEK, ⟨fun e he x => ?_⟩, fun c => ⟨fun hc => ⟨hEK hc, hcen c hc, hord c hc⟩,
    fun ⟨h1, h2, h3⟩ => hchar c h1 h2 h3⟩, hdis, hdec, hcard⟩
  -- normality
  refine hchar _ (C.hKn.conj_mem e (hEK he) x) (fun q hq => ?_) ?_
  · have hq' : x⁻¹ * q * x ∈ C.Q := by
      have := C.hQn.conj_mem q hq x⁻¹
      simpa using this
    have h := hcen e he _ hq'
    calc x * e * x⁻¹ * q = x * (e * (x⁻¹ * q * x)) * x⁻¹ := by group
      _ = x * ((x⁻¹ * q * x) * e) * x⁻¹ := by rw [h]
      _ = q * (x * e * x⁻¹) := by group
  · have : orderOf (x * e * x⁻¹) = orderOf e := by
      have := MulEquiv.orderOf_eq (MulAut.conj x) e
      simpa [MulAut.conj_apply] using this
    rw [this]; exact hord e he

end CFSG.LeanEval.Ore.M3B.KerQ
