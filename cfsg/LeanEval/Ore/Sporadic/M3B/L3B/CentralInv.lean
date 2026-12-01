module

public import LeanEval.Ore.Sporadic.M3B.L3B.SylowLift
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# L3B: a central involution of `C_H(y)` lifting `ρ(z)`

Abstract setting: `ρ : H →* R` with `ker ρ` a `3`-group (`o(q) ∣ 3^13`), `y` of order `5`, and `z ∈ H`
an involution whose image is central in `ρ(H)`.  If `C_{ker ρ}(y)` lies in a central subgroup `Z` of
exponent `3`, there is an involution `x` with `ρ x = ρ z` that is central in `C_H(y)`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

variable {H R : Type*} [Group H] [Finite H] [Group R]

/-- Main abstract statement: for `ρ : H → R` with `3`-group kernel, `y` of order `5` and `z` an
involution with central image, `C_{ker ρ}(y) ≤ Z` yields an involution `x` with `ρ x = ρ z`
central in `C_H(y)`. -/
theorem central_inv (ρ : H →* R) (h3 : ∀ q ∈ ρ.ker, orderOf q ∣ 3 ^ 13)
    {y zH : H} (hy : orderOf y = 5) (hz : orderOf zH = 2)
    (hzc : ∀ h : H, ρ h * ρ zH = ρ zH * ρ h)
    (Z : Subgroup H) (hZ3 : ∀ z ∈ Z, z ^ 3 = 1) (hZc : ∀ z ∈ Z, ∀ h : H, z * h = h * z)
    (hCN : ∀ q ∈ ρ.ker, q * y = y * q → q ∈ Z) :
    ∃ x : H, orderOf x = 2 ∧ ρ x = ρ zH ∧ ∀ c : H, c * y = y * c → c * x = x * c := by
  haveI : (ρ.ker).Normal := MonoidHom.normal_ker ρ
  have hp5 : (5 : ℕ).Prime := by norm_num
  haveI : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hN5 : ¬ 5 ∣ Nat.card ρ.ker := by
    intro h5
    obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' 5 h5
    have h := h3 q q.2
    rw [Subgroup.orderOf_coe, hq] at h
    omega
  have hρz1 : ρ zH ≠ 1 := by
    intro h1
    have h := h3 zH h1
    rw [hz] at h
    have : (2 : ℕ) ∣ 3 ^ 13 := h
    omega
  -- conjugating `y` by `zH`
  set y' : H := zH * y * zH⁻¹ with hy'
  have hy'o : orderOf y' = 5 := by rw [hy', ← hy]; exact orderOf_injective (MulAut.conj zH).toMonoidHom (MulAut.conj zH).injective y
  have hyy' : y' * y⁻¹ ∈ ρ.ker := by
    rw [MonoidHom.mem_ker, hy']
    simp only [map_mul, map_inv]
    have := hzc y
    calc ρ zH * ρ y * (ρ zH)⁻¹ * (ρ y)⁻¹ = (ρ zH * ρ y) * (ρ zH)⁻¹ * (ρ y)⁻¹ := by group
      _ = (ρ y * ρ zH) * (ρ zH)⁻¹ * (ρ y)⁻¹ := by rw [← this]
      _ = 1 := by group
  obtain ⟨h, hhS, k, hk, hhk⟩ := lift_conj hp5 hN5 hy hy'o hyy'
  -- `ρ h` is a power of `ρ y`
  have hρh : ∃ j : ℤ, ρ h = ρ y ^ j := by
    have hmem : ρ h ∈ (Subgroup.zpowers y ⊔ ρ.ker).map ρ := ⟨h, hhS, rfl⟩
    rw [Subgroup.map_sup, MonoidHom.map_zpowers] at hmem
    have hk0 : ρ.ker.map ρ ≤ ⊥ := by
      rintro _ ⟨q, hq, rfl⟩; exact hq
    have : (Subgroup.zpowers (ρ y) ⊔ ρ.ker.map ρ) = Subgroup.zpowers (ρ y) :=
      sup_eq_left.2 (hk0.trans bot_le)
    rw [this] at hmem
    exact Subgroup.mem_zpowers_iff.mp hmem |>.imp fun j hj => hj.symm
  obtain ⟨j, hj⟩ := hρh
  set x₀ : H := h * zH with hx₀
  have hx₀y : x₀ * y * x₀⁻¹ = y ^ k := by
    rw [hx₀]
    calc h * zH * y * (h * zH)⁻¹ = h * (zH * y * zH⁻¹) * h⁻¹ := by group
      _ = y ^ k := hhk
  -- `y ^ k = y`
  have hyk : y ^ k = y := by
    have hρ1 : ρ (y ^ k) = ρ y := by
      rw [← hx₀y]; simp only [map_mul, map_inv, hx₀, hj]
      have hc1 : ρ y ^ j * ρ zH * ρ y * (ρ y ^ j * ρ zH)⁻¹ = ρ y := by
        have c1 : Commute (ρ y ^ j) (ρ y) := (Commute.refl _).zpow_left j
        have c2 : Commute (ρ zH) (ρ y) := (hzc y).symm
        calc ρ y ^ j * ρ zH * ρ y * (ρ y ^ j * ρ zH)⁻¹
            = ρ y ^ j * (ρ zH * ρ y * (ρ zH)⁻¹) * (ρ y ^ j)⁻¹ := by group
          _ = ρ y ^ j * ρ y * (ρ y ^ j)⁻¹ := by rw [c2.eq]; group
          _ = ρ y := by rw [c1.eq]; group
      exact hc1
    have hker' : y ^ (k - 1) ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, zpow_sub_one, map_mul, map_inv, hρ1]; exact mul_inv_cancel _
    have h1 := h3 _ hker'
    have h2 : orderOf (y ^ (k - 1)) ∣ 5 := by
      rw [← hy]; exact orderOf_dvd_of_pow_eq_one (by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow])
    have h5 : orderOf (y ^ (k - 1)) = 1 := by
      have := Nat.dvd_gcd h1 h2
      have hg : Nat.gcd (3 ^ 13) 5 = 1 := by norm_num
      rw [Nat.gcd_comm] at this
      have : orderOf (y ^ (k - 1)) ∣ Nat.gcd (3 ^ 13) 5 := Nat.dvd_gcd h1 h2
      rw [hg] at this; exact Nat.dvd_one.mp this
    have : y ^ (k - 1) = 1 := orderOf_eq_one_iff.mp h5
    calc y ^ k = y ^ (k - 1) * y := by rw [← zpow_add_one]; congr 1; ring
      _ = y := by rw [this, one_mul]
  have hx₀c : x₀ * y = y * x₀ := by
    have := hx₀y; rw [hyk] at this
    calc x₀ * y = (x₀ * y * x₀⁻¹) * x₀ := by group
      _ = y * x₀ := by rw [this]
  -- powers: `x₁ = x₀ ^ 5`, `x = x₁ ^ (3 ^ 13)`
  have hρz2 : orderOf (ρ zH) = 2 := by
    apply orderOf_eq_prime
    · rw [← map_pow, ← hz, pow_orderOf_eq_one, map_one]
    · exact hρz1
  have hpowz : ∀ n : ℕ, n % 2 = 1 → ρ zH ^ n = ρ zH := by
    intro n hn; rw [← pow_mod_orderOf, hρz2, hn, pow_one]
  have hρy5 : ρ y ^ 5 = 1 := by rw [← map_pow, ← hy, pow_orderOf_eq_one, map_one]
  have hcomm_yz : Commute (ρ y) (ρ zH) := hzc y
  have hρx₀ : ρ x₀ = ρ y ^ j * ρ zH := by rw [hx₀, map_mul, hj]
  have hρpow : ∀ m : ℕ, ρ (x₀ ^ (5 * m)) = ρ zH ^ (5 * m) := by
    intro m
    rw [map_pow, hρx₀, Commute.mul_pow (hcomm_yz.zpow_left j)]
    have : (ρ y ^ j) ^ (5 * m) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, show j * ((5 * m : ℕ) : ℤ) = (5 : ℤ) * (j * m) by push_cast; ring,
        zpow_mul]
      have : ρ y ^ (5 : ℤ) = 1 := by exact_mod_cast hρy5
      rw [this, one_zpow]
    rw [this, one_mul]
  set x₁ : H := x₀ ^ 5 with hx₁
  have hρx₁ : ρ x₁ = ρ zH := by
    have := hρpow 1
    rw [mul_one] at this
    rw [hx₁, this]; exact hpowz 5 (by norm_num)
  have hx₁y : x₁ * y = y * x₁ := ((Commute.pow_left (show Commute x₀ y from hx₀c) 5)).eq
  have hx₁sq : x₁ ^ 2 ∈ ρ.ker := by
    rw [MonoidHom.mem_ker, map_pow, hρx₁, ← hρz2]; exact pow_orderOf_eq_one _
  set x : H := x₁ ^ (3 ^ 13) with hx
  have hρx : ρ x = ρ zH := by
    rw [hx, map_pow, hρx₁]; exact hpowz _ (by norm_num)
  have hxy : x * y = y * x := (Commute.pow_left (show Commute x₁ y from hx₁y) _).eq
  have hxx : x ^ 2 = 1 := by
    rw [hx, ← pow_mul, mul_comm, pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp (h3 _ hx₁sq)
  have hx1 : x ≠ 1 := by
    intro h; rw [h, map_one] at hρx; exact hρz1 hρx.symm
  have hxo : orderOf x = 2 := orderOf_eq_prime hxx hx1
  refine ⟨x, hxo, hρx, fun c hc => ?_⟩
  -- centrality
  have hcy : Commute c y := hc
  have hxyC : Commute x y := hxy
  set n : H := x⁻¹ * (c * x * c⁻¹) with hn
  have hnker : n ∈ ρ.ker := by
    rw [MonoidHom.mem_ker, hn]
    simp only [map_mul, map_inv, hρx]
    have := hzc c
    calc (ρ zH)⁻¹ * (ρ c * ρ zH * (ρ c)⁻¹) = (ρ zH)⁻¹ * (ρ zH * ρ c) * (ρ c)⁻¹ := by
          rw [← this]; group
      _ = 1 := by group
  have hny : n * y = y * n := by
    have h1 : Commute (c * x * c⁻¹) y := ((hcy.mul_left hxyC).mul_left hcy.inv_left)
    exact (hxyC.inv_left.mul_left h1).eq
  have hnZ := hCN n hnker hny
  have hn2 : n ^ 2 = 1 := by
    have hx'2 : (c * x * c⁻¹) ^ 2 = 1 := by
      calc (c * x * c⁻¹) ^ 2 = c * x ^ 2 * c⁻¹ := conj_pow
        _ = 1 := by rw [hxx]; group
    have hxn : c * x * c⁻¹ = x * n := by rw [hn]; group
    rw [hxn] at hx'2
    have hc' : Commute x n := (hZc n hnZ x).symm
    rw [hc'.mul_pow, hxx, one_mul] at hx'2
    exact hx'2
  have hn1 : n = 1 := by
    have h3' := hZ3 n hnZ
    calc n = n ^ 3 * (n ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3', hn2]; group
  have : c * x * c⁻¹ = x := by
    have : c * x * c⁻¹ = x * n := by rw [hn]; group
    rw [this, hn1, mul_one]
  calc c * x = (c * x * c⁻¹) * c := by group
    _ = x * c := by rw [this]

end CFSG.LeanEval.Ore.M3B
