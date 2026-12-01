module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.OrderOfElement

/-!
# An involution of a group with a cyclic Sylow 2-subgroup of order 2 inverts a `q`-element

`G` finite, `Nat.card G = 2 * m` with `m` odd, `t` an involution, and no `q`-element commutes with a conjugate
of `t`.  Then some conjugate of `t` inverts some element of order `q` (Burnside's normal 2-complement
theorem, Frattini's argument, and the fixed-point-free action of an involution on a `q`-group).
-/

public section

namespace CFSG.LeanEval.Ore.M

open Subgroup
open scoped Pointwise

theorem mem_zpowers_involution {G : Type*} [Group G] {t : G} (ht : t ^ 2 = 1) {x : G}
    (hx : x ∈ zpowers t) : x = 1 ∨ x = t := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · left
    have : t ^ n = (t ^ 2) ^ (n / 2) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
    rw [this, ht, one_zpow]
  · right
    have : t ^ n = (t ^ 2) ^ (n / 2) * t := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add_one]; congr 1; omega
    rw [this, ht, one_zpow, one_mul]

/-- a fixed-point-free involutory automorphism (conjugation by `t`, `t²=1`) of a finite subgroup `Q` inverts it -/
theorem inverts_of_fixed_free {G : Type*} [Group G] {t : G} (ht : t * t = 1) (Q : Subgroup G) [Finite Q]
    (hQ : ∀ x ∈ Q, t * x * t⁻¹ ∈ Q) (hfree : ∀ x ∈ Q, t * x * t⁻¹ = x → x = 1) {z : G} (hz : z ∈ Q) :
    t * z * t⁻¹ = z⁻¹ := by
  let φ : Q → Q := fun x => ⟨(x : G)⁻¹ * (t * x * t⁻¹), Q.mul_mem (Q.inv_mem x.2) (hQ x x.2)⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only [φ] at h
    have hc : t * ((y : G) * (x : G)⁻¹) * t⁻¹ = (y : G) * (x : G)⁻¹ := by
      have h2 : (y : G) * (x : G)⁻¹ = (t * (y : G) * t⁻¹) * (t * (x : G) * t⁻¹)⁻¹ := by
        have := h
        calc (y : G) * (x : G)⁻¹ = (y : G) * ((y : G)⁻¹ * (t * y * t⁻¹)) * (t * x * t⁻¹)⁻¹ := by
              rw [← h]; group
          _ = (t * (y : G) * t⁻¹) * (t * (x : G) * t⁻¹)⁻¹ := by group
      calc t * ((y : G) * (x : G)⁻¹) * t⁻¹ = (t * (y : G) * t⁻¹) * (t * (x : G) * t⁻¹)⁻¹ := by group
        _ = (y : G) * (x : G)⁻¹ := h2.symm
    have h1 := hfree _ (Q.mul_mem y.2 (Q.inv_mem x.2)) hc
    exact Subtype.ext (mul_inv_eq_one.1 h1).symm
  obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 hinj) ⟨z, hz⟩
  have hx' : (x : G)⁻¹ * (t * x * t⁻¹) = z := congrArg Subtype.val hx
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  rw [hti] at hx'
  rw [← hx', hti]
  apply eq_inv_of_mul_eq_one_left
  have e : t * ((x : G)⁻¹ * (t * x * t)) * t * ((x : G)⁻¹ * (t * x * t)) =
      t * (x : G)⁻¹ * t * x * (t * t) * (x : G)⁻¹ * t * x * t := by group
  rw [e, ht]
  calc t * (x : G)⁻¹ * t * x * 1 * (x : G)⁻¹ * t * x * t
      = t * (x : G)⁻¹ * (t * t) * x * t := by group
    _ = t * (x : G)⁻¹ * 1 * x * t := by rw [ht]
    _ = t * t := by group
    _ = 1 := ht


theorem card_factorization_two {m : ℕ} (hm : Odd m) :
    (2 * m).factorization 2 = 1 := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have h2 : ¬ 2 ∣ m := by obtain ⟨k, hk⟩ := hm; omega
  rw [Nat.factorization_mul (by norm_num) hm0]
  simp [Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2]

/-- **inversion lemma** -/
theorem inverting_involution {G : Type*} [Group G] [Finite G] {q m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {t : G} (ht : orderOf t = 2) (hcard : Nat.card G = 2 * m) (hm : Odd m)
    (hfix : ∀ k x : G, orderOf x = q → x * (k * t * k⁻¹) ≠ (k * t * k⁻¹) * x)
    {z : G} (hz : orderOf z = q) :
    ∃ k z' : G, orderOf z' = q ∧ (k * t * k⁻¹) * z' * (k * t * k⁻¹)⁻¹ = z'⁻¹ := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have ht2 : t ^ 2 = 1 := by rw [← ht]; exact pow_orderOf_eq_one t
  have ht1 : t ≠ 1 := by intro h; rw [h, orderOf_one] at ht; omega
  have hcardP : Nat.card (zpowers t) = 2 ^ (Nat.card G).factorization 2 := by
    rw [Nat.card_zpowers, ht, hcard, card_factorization_two hm]; norm_num
  let P : Sylow 2 G := Sylow.ofCard (zpowers t) hcardP
  have hPcoe : (P : Subgroup G) = zpowers t := rfl
  have hnorm : Subgroup.normalizer (P : Subgroup G) ≤ Subgroup.centralizer (P : Set G) := by
    intro g hg
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have hh' : h ∈ zpowers t := hh
    have hgt : g * t * g⁻¹ ∈ zpowers t := by
      have := (Subgroup.mem_normalizer_iff.1 hg t).1 (by rw [hPcoe]; exact Subgroup.mem_zpowers t)
      simpa [hPcoe] using this
    have hord : orderOf (g * t * g⁻¹) = 2 := by
      have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective t
      simpa [MulAut.conj_apply, ht] using this
    have hgt' : g * t * g⁻¹ = t := by
      rcases mem_zpowers_involution ht2 hgt with h1 | h1
      · rw [h1, orderOf_one] at hord; omega
      · exact h1
    rcases mem_zpowers_involution ht2 hh' with h1 | h1
    · rw [h1]; simp
    · rw [h1]
      have : g * t = t * g := by
        calc g * t = (g * t * g⁻¹) * g := by group
          _ = t * g := by rw [hgt']
      exact this.symm
  -- Burnside: normal 2-complement
  haveI : Finite (Sylow 2 G) := inferInstance
  have hcompl := MonoidHom.ker_transferSylow_isComplement' P hnorm
  set f := MonoidHom.transferSylow P hnorm with hf
  set N : Subgroup G := f.ker with hN
  haveI hNn : N.Normal := MonoidHom.normal_ker f
  have hPcard : Nat.card (P : Subgroup G) = 2 := by rw [hPcoe, Nat.card_zpowers, ht]
  have hNcard : Nat.card N = m := by
    have h := hcompl.card_mul
    rw [hcard, hPcard] at h
    omega
  have htN : t ∉ N := by
    intro h
    have hd := hcompl.disjoint
    have htP : t ∈ (P : Subgroup G) := by rw [hPcoe]; exact Subgroup.mem_zpowers t
    have := hd.le_bot ⟨h, htP⟩
    exact ht1 (by simpa using this)
  have hfsq : ∀ x : G, f x ^ 2 = 1 := by
    intro x
    have := pow_card_eq_one' (G := (P : Subgroup G)) (x := f x)
    rwa [hPcard] at this
  have hu2 : ∀ x : G, x ^ 2 ∈ N := by
    intro x
    rw [hN, MonoidHom.mem_ker, map_pow]; exact hfsq x
  have hordN : ∀ x : G, orderOf x = q → x ∈ N := by
    intro x hx
    have h1 : f x ^ q = 1 := by rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
    have hd1 : orderOf (f x) ∣ q := orderOf_dvd_of_pow_eq_one h1
    have hd2 : orderOf (f x) ∣ 2 := orderOf_dvd_of_pow_eq_one (hfsq x)
    have hcop : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).2 hq2
    have : orderOf (f x) = 1 := Nat.eq_one_of_dvd_coprimes hcop hd1 hd2
    rw [hN, MonoidHom.mem_ker]; exact orderOf_eq_one_iff.1 this
  -- a Sylow q-subgroup of N containing z
  have hzN : z ∈ N := hordN z hz
  let zN : N := ⟨z, hzN⟩
  have hzNo : orderOf zN = q := by rw [← Subgroup.orderOf_coe]; exact hz
  have hpg : IsPGroup q (zpowers zN) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hzNo, pow_one])
  obtain ⟨Qs, hQs⟩ := hpg.exists_le_sylow
  set Q' : Subgroup G := Subgroup.map N.subtype (Qs : Subgroup N) with hQ'
  have hfr := Sylow.normalizer_sup_eq_top Qs
  obtain ⟨u, hun, huN⟩ : ∃ u ∈ Subgroup.normalizer Q', u ∉ N := by
    by_contra hcon
    push Not at hcon
    have hle : Subgroup.normalizer Q' ≤ N := fun u hu => hcon u hu
    rw [sup_eq_right.2 hle] at hfr
    apply htN
    rw [hfr]; exact Subgroup.mem_top t
  -- an involution `t₀ ∈ N_G(Q')`
  have hoeven : Even (orderOf u) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    apply huN
    obtain ⟨k, hk⟩ := hodd
    have : u = (u ^ 2) ^ (k + 1) := by
      rw [← pow_mul]
      have h1 : u ^ (2 * (k + 1)) = u ^ (orderOf u) * u := by
        rw [hk, ← pow_succ]; congr 1
      rw [h1, pow_orderOf_eq_one, one_mul]
    rw [this]; exact Subgroup.pow_mem N (hu2 u) _
  obtain ⟨r, hr⟩ := hoeven
  have hr0 : r ≠ 0 := by
    intro h0
    have := orderOf_pos u
    omega
  set t0 := u ^ r with ht0
  have ht0o : orderOf t0 = 2 := by
    rw [ht0, orderOf_pow_of_dvd hr0 ⟨2, by omega⟩]
    exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hr0) (by omega)
  have ht0n : t0 ∈ Subgroup.normalizer Q' := Subgroup.pow_mem _ hun r
  have ht0sq : t0 * t0 = 1 := by
    have := pow_orderOf_eq_one t0
    rwa [ht0o, sq] at this
  -- `t0` is a conjugate of `t`
  have hcard0 : Nat.card (zpowers t0) = 2 ^ (Nat.card G).factorization 2 := by
    rw [Nat.card_zpowers, ht0o, hcard, card_factorization_two hm]; norm_num
  let P0 : Sylow 2 G := Sylow.ofCard (zpowers t0) hcard0
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq G P P0
  have hkt : k * t * k⁻¹ = t0 := by
    have hP0 : (P0 : Subgroup G) = MulAut.conj k • (P : Subgroup G) := by
      rw [← hk, Sylow.smul_def, Sylow.pointwise_smul_def]
    have ht0P0 : t0 ∈ (P0 : Subgroup G) := Subgroup.mem_zpowers t0
    rw [hP0, Subgroup.mem_smul_pointwise_iff_exists] at ht0P0
    obtain ⟨s, hs, hst0⟩ := ht0P0
    have hs' : s ∈ zpowers t := by rw [← hPcoe]; exact hs
    have ht0ne : t0 ≠ 1 := by intro h; rw [h, orderOf_one] at ht0o; omega
    rcases mem_zpowers_involution ht2 hs' with h1 | h1
    · exfalso; apply ht0ne; rw [← hst0, h1]; simp
    · rw [← hst0, h1]; simp [MulAut.conj_apply]
  have hQcl : ∀ x ∈ Q', t0 * x * t0⁻¹ ∈ Q' := fun x hx => ((Subgroup.mem_normalizer_iff.1 ht0n x).1 hx)
  have hfree : ∀ x ∈ Q', t0 * x * t0⁻¹ = x → x = 1 := by
    intro x hxQ hxc
    by_contra hx1
    obtain ⟨xN, hxQs, rfl⟩ := Subgroup.mem_map.1 hxQ
    obtain ⟨n, hn⟩ := (IsPGroup.iff_orderOf (G := (Qs : Subgroup N)) (p := q)).1 Qs.isPGroup' ⟨xN, hxQs⟩
    have hxo : orderOf (xN : G) = q ^ n := by
      have h1 : orderOf (xN : G) = orderOf xN := Subgroup.orderOf_coe xN
      have h2 : orderOf (⟨xN, hxQs⟩ : (Qs : Subgroup N)) = orderOf xN := Subgroup.orderOf_mk xN hxQs
      rw [h1, ← h2, hn]
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [pow_zero, orderOf_eq_one_iff] at hxo
      exact hx1 (by simpa using hxo)
    set x' : G := (xN : G) ^ (q ^ (n - 1)) with hx'
    have hdvd : q ^ (n - 1) ∣ orderOf (xN : G) := by
      rw [hxo]; exact pow_dvd_pow q (Nat.sub_le n 1)
    have hx'o : orderOf x' = q := by
      rw [hx', orderOf_pow_of_dvd (pow_ne_zero _ hq.ne_zero) hdvd, hxo]
      rw [Nat.pow_div (Nat.sub_le n 1) hq.pos]
      have : n - (n - 1) = 1 := by omega
      rw [this, pow_one]
    have hcomm : t0 * x' * t0⁻¹ = x' := by
      rw [hx', ← conj_pow]
      have : t0 * (xN : G) * t0⁻¹ = (xN : G) := hxc
      rw [this]
    refine hfix k x' hx'o ?_
    rw [hkt]
    exact (mul_inv_eq_iff_eq_mul.1 hcomm).symm
  have hzQ : z ∈ Q' := Subgroup.mem_map.2 ⟨zN, hQs (Subgroup.mem_zpowers zN), rfl⟩
  have hinv := inverts_of_fixed_free ht0sq Q' hQcl hfree hzQ
  exact ⟨k, z, hz, by rw [hkt]; exact hinv⟩

end CFSG.LeanEval.Ore.M
