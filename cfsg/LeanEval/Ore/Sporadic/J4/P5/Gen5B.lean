module

public import LeanEval.Ore.Sporadic.J4.P5.Gen5A

/-!
# Generic `p = 5`: no `2`-element commutes with an element of order `7`

`C` has order `6720 = 2^6·3·5·7`.  If `x7 ∈ C` has order `7`, `m ∈ C` has order `3` and
`m x7 m⁻¹ = x7²`, `t ∈ C` has order `5` and commutes with `x7`, and `C` has nine pairwise distinct
Sylow `7`-subgroups, then `|N_C(⟨x7⟩)| = 105`; so every `2`-element of `C` commuting with `x7`
is trivial.
-/

public section

namespace CFSG.LeanEval.Ore.J4P5

open Subgroup

variable {G : Type*} [Group G] [Finite G]

theorem odd7 {C : Subgroup G} {t x7 m : G} (hC : Nat.card C = 6720) (ht : t ∈ C)
    (ht5 : orderOf t = 5) (hx : x7 ∈ C) (hx7 : x7 ^ 7 = 1) (hx1 : x7 ≠ 1) (htx : t * x7 = x7 * t)
    (hm : m ∈ C) (hm3 : m ^ 3 = 1) (hmx : m * x7 * m⁻¹ = x7 ^ 2) (c : Fin 9 → G)
    (hc : ∀ i, c i ∈ C)
    (hdist : ∀ i j : Fin 9, i < j → ∀ k : ℕ, k < 7 →
      c i * x7 * (c i)⁻¹ ≠ (c j * x7 * (c j)⁻¹) ^ k)
    {z : G} (hz : z ∈ C) (hz64 : z ^ 64 = 1) (hzx : z * x7 = x7 * z) : z = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set H := C with hH
  have hfac : (Nat.card C).factorization 7 = 1 := by
    rw [hC, Nat.factorization_def _ (by norm_num : Nat.Prime 7)]
    have : padicValNat 7 6720 = 1 := by decide +kernel
    exact this
  -- elements of the group `C`
  let X : C := ⟨x7, hx⟩
  let Cs : Fin 9 → C := fun i => ⟨c i, hc i⟩
  let Yc : Fin 9 → C := fun i => Cs i * X * (Cs i)⁻¹
  have hX7 : X ^ 7 = 1 := Subtype.ext (by simpa [X] using hx7)
  have hX1 : X ≠ 1 := fun h => hx1 (congrArg Subtype.val h)
  have hYcoe : ∀ i, ((Yc i : C) : G) = c i * x7 * (c i)⁻¹ := fun i => rfl
  have hY7 : ∀ i, Yc i ^ 7 = 1 := fun i => by
    have : (Cs i * X * (Cs i)⁻¹) ^ 7 = Cs i * X ^ 7 * (Cs i)⁻¹ := conj_pow
    show (Cs i * X * (Cs i)⁻¹) ^ 7 = 1
    rw [this, hX7]; group
  have hY1 : ∀ i, Yc i ≠ 1 := fun i h => by
    apply hX1
    have : X = (Cs i)⁻¹ * (Cs i * X * (Cs i)⁻¹) * Cs i := by group
    rw [this]
    show (Cs i)⁻¹ * Yc i * Cs i = 1
    rw [h]; group
  have hYo : ∀ i, orderOf (Yc i) = 7 := fun i => orderOf_eq_prime (hY7 i) (hY1 i)
  have hPc : ∀ i, Nat.card (zpowers (Yc i)) = 7 ^ (Nat.card C).factorization 7 := fun i => by
    rw [Nat.card_zpowers, hYo, hfac]; simp
  let f : Fin 9 → Sylow 7 C := fun i => Sylow.ofCard (zpowers (Yc i)) (hPc i)
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have key : ∀ i j : Fin 9, i < j → f i = f j → False := by
      intro i j hlt hfij
      have hsub : zpowers (Yc i) = zpowers (Yc j) := by
        have := congrArg (fun S : Sylow 7 C => (S : Subgroup C)) hfij
        exact this
      have hmem : Yc i ∈ zpowers (Yc j) := hsub ▸ mem_zpowers _
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hmem
      have hk' : (Yc j) ^ (k % 7).toNat = Yc i := by
        have h1 := zpow_mod_orderOf (Yc j) k
        rw [hYo] at h1
        have h2 : (Yc j) ^ (k % 7) = Yc i := by rw [← hk]; exact_mod_cast h1
        have h3 : 0 ≤ k % 7 := Int.emod_nonneg _ (by norm_num)
        rw [← h2, ← zpow_natCast, Int.toNat_of_nonneg h3]
      have hk7 : (k % 7).toNat < 7 := by
        have : k % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
        omega
      apply hdist i j hlt (k % 7).toNat hk7
      have := congrArg Subtype.val hk'
      simpa [hYcoe] using this.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact key i j hlt hij
    · exact key j i hgt hij.symm
  have h9 : 9 ≤ Nat.card (Sylow 7 C) := by
    have := Nat.card_le_card_of_injective f hf
    simpa using this
  -- the normaliser of `⟨X⟩`
  have hPX : Nat.card (zpowers X) = 7 ^ (Nat.card C).factorization 7 := by
    rw [Nat.card_zpowers, orderOf_eq_prime hX7 hX1, hfac]; simp
  let SX : Sylow 7 C := Sylow.ofCard (zpowers X) hPX
  have hSX : (SX : Subgroup C) = zpowers X := rfl
  set Nn : Subgroup C := Subgroup.normalizer (SX : Subgroup C) with hNn
  have hcard := Sylow.card_eq_index_normalizer SX
  have hmod := card_sylow_modEq_one 7 C
  have hNidx : Nat.card Nn * Nn.index = 6720 := by
    rw [← hC]; exact Subgroup.card_mul_index Nn
  have hmemN : ∀ w : C, (∀ h ∈ zpowers X, w * h * w⁻¹ ∈ zpowers X) → w ∈ Nn := by
    intro w hw
    rw [hNn, hSX]
    exact Subgroup.mem_normalizer_fintype hw
  -- orders `3`, `5`, `7` in the normaliser
  have hTn : (⟨t, ht⟩ : C) ∈ Nn := by
    apply hmemN
    intro h hh
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hh
    have : (⟨t, ht⟩ : C) * X = X * ⟨t, ht⟩ := Subtype.ext htx
    have hc' : Commute (⟨t, ht⟩ : C) X := this
    have := (hc'.zpow_right k).eq
    rw [this]; simpa using mem_zpowers_iff.2 ⟨k, rfl⟩
  have hXn : X ∈ Nn := by
    apply hmemN
    intro h hh
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hh
    have : X * X ^ k * X⁻¹ = X ^ k := by
      calc X * X ^ k * X⁻¹ = X ^ k * X * X⁻¹ := by
            rw [((Commute.refl X).zpow_right k).eq]
        _ = X ^ k := by group
    rw [this]; exact hh
  let M : C := ⟨m, hm⟩
  have hMn : M ∈ Nn := by
    apply hmemN
    intro h hh
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hh
    have e : M * X ^ k * M⁻¹ = (X ^ 2) ^ k := by
      have : M * X * M⁻¹ = X ^ 2 := Subtype.ext (by simpa [M, X] using hmx)
      rw [show M * X ^ k * M⁻¹ = (M * X * M⁻¹) ^ k from conj_zpow.symm, this]
    rw [e]
    exact ⟨2 * k, by simp [zpow_mul]⟩
  have hMo : orderOf M = 3 := by
    have hM1 : M ≠ 1 := by
      intro h1
      have : x7 = x7 ^ 2 := by
        have := hmx; rw [show m = 1 from congrArg Subtype.val h1] at this; simpa using this
      apply hx1
      have : x7 * x7 = x7 * 1 := by rw [mul_one, ← pow_two]; exact this.symm
      exact mul_left_cancel this
    exact orderOf_eq_prime (p := 3) (hp := ⟨by norm_num⟩) (Subtype.ext (by simpa [M] using hm3)) hM1
  have d5 : 5 ∣ Nat.card Nn := by
    have := Subgroup.orderOf_dvd_natCard Nn hTn
    rwa [Subgroup.orderOf_mk, ht5] at this
  have d7 : 7 ∣ Nat.card Nn := by
    have := Subgroup.orderOf_dvd_natCard Nn hXn
    rwa [orderOf_eq_prime hX7 hX1] at this
  have d3 : 3 ∣ Nat.card Nn := by
    have := Subgroup.orderOf_dvd_natCard Nn hMn
    rwa [hMo] at this
  have h105 : 105 ∣ Nat.card Nn :=
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 15 7)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 5) d3 d5) d7)
  obtain ⟨q, hq⟩ := h105
  have hidx : Nat.card (Sylow 7 C) = Nn.index := hcard
  have hn9 : 9 ≤ Nn.index := hidx ▸ h9
  have hn7 : Nn.index % 7 = 1 := by
    have := hmod; rw [hidx] at this; exact this
  have hqn : q * Nn.index = 64 := by
    rw [hq] at hNidx; nlinarith
  have hnd : Nn.index ∣ 64 := ⟨q, by rw [← hqn]; ring⟩
  have hn64 : Nn.index = 64 := by
    have : Nn.index ∣ 2 ^ 6 := by simpa using hnd
    obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 this
    rw [hi'] at hn9 hn7 ⊢
    interval_cases i <;> simp_all
  have hq1 : q = 1 := by rw [hn64] at hqn; omega
  have hN105 : Nat.card Nn = 105 := by rw [hq, hq1]
  -- `z` normalises `⟨X⟩`
  let Z : C := ⟨z, hz⟩
  have hZn : Z ∈ Nn := by
    apply hmemN
    intro h hh
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hh
    have hcz : Commute Z X := Subtype.ext hzx
    have := (hcz.zpow_right k).eq
    have e : Z * X ^ k * Z⁻¹ = X ^ k := by rw [this]; group
    rw [e]; exact hh
  have hZ64 : (⟨Z, hZn⟩ : Nn) ^ 64 = 1 :=
    Subtype.ext (Subtype.ext (by simpa [Z] using hz64))
  have d1 : orderOf (⟨Z, hZn⟩ : Nn) ∣ 105 := hN105 ▸ orderOf_dvd_natCard _
  have d2 : orderOf (⟨Z, hZn⟩ : Nn) ∣ 64 := orderOf_dvd_of_pow_eq_one hZ64
  have : orderOf (⟨Z, hZn⟩ : Nn) = 1 :=
    Nat.eq_one_of_dvd_one (by
      have := Nat.dvd_gcd d1 d2
      simpa using this)
  have h1 := orderOf_eq_one_iff.1 this
  have := congrArg (fun w : Nn => ((w : C) : G)) h1
  simpa [Z] using this

end CFSG.LeanEval.Ore.J4P5
