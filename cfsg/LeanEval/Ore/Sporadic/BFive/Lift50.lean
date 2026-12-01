module

public import LeanEval.Ore.Sporadic.BFive.Conj25
public import LeanEval.Ore.Sporadic.BMBridge

/-!
# Lifting order-25 conjugacy from `B` to `C(tGmat)`

`C(tGmat)` is a central extension of `B` by the involution `tC` (`πB` has kernel `⟨tC⟩`).  Since
`tC` is central of order 2 and `25` is odd, order-25 elements of `C(tGmat)` map to order-25 elements
of `B` and two of them are conjugate in `C(tGmat)` as soon as their images are conjugate in `B`
(`cgen_order25_conj`); `cgen_cover25` is the resulting cover statement used for the class 50a.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BM

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint

/-- the central involution of `C(tGmat)` -/
@[expose] noncomputable def tC : ↥(cent tGmat) :=
  ⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩

/-- `tC` is an involution. -/
theorem tC_sq : tC ^ 2 = 1 := by
  have := pow_orderOf_eq_one tGmat
  rw [orderOf_tGmat] at this
  apply Subtype.ext
  simpa [tC] using this

/-- `tC` is central in `C(tGmat)`. -/
theorem tC_central (c : ↥(cent tGmat)) : c * tC = tC * c := by
  apply Subtype.ext
  exact Subgroup.mem_centralizer_singleton_iff.1 c.2

/-- An order-25 element of `C(tGmat)` maps to an order-25 element of `B`. -/
theorem orderOf_πB_of_order25 {y : ↥(cent tGmat)} (hy : orderOf y = 25) :
    orderOf (πB y) = 25 := by
  have h25 : (πB y) ^ 25 = 1 := by rw [← map_pow, ← hy, pow_orderOf_eq_one, map_one]
  have hdvd : orderOf (πB y) ∣ 5 ^ 2 := by
    rw [show (5 : ℕ) ^ 2 = 25 by norm_num]; exact orderOf_dvd_of_pow_eq_one h25
  obtain ⟨k, hk, hke⟩ := (Nat.dvd_prime_pow (by norm_num)).1 hdvd
  have hk2 : k = 2 := by
    by_contra hne
    have h5 : (πB y) ^ 5 = 1 := by
      have : orderOf (πB y) ∣ 5 := by
        rw [hke]
        have : k ≤ 1 := by omega
        exact (pow_dvd_pow 5 this)
      exact orderOf_dvd_iff_pow_eq_one.1 this
    have hker : y ^ 5 ∈ πB.ker := by rw [MonoidHom.mem_ker, map_pow]; exact h5
    rw [πB_ker] at hker
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hker
    have hsq : (y ^ 5) ^ 2 = 1 := by
      rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      change (tC ^ 2) ^ n = 1
      rw [tC_sq, one_zpow]
    have h25y : y ^ 25 = 1 := hy ▸ pow_orderOf_eq_one y
    have h25' : (y ^ 5) ^ 5 = 1 := by rw [← pow_mul]; simpa using h25y
    have : y ^ 5 = 1 := by
      have d2 := orderOf_dvd_of_pow_eq_one hsq
      have d5 := orderOf_dvd_of_pow_eq_one h25'
      have : orderOf (y ^ 5) = 1 := Nat.eq_one_of_dvd_one (by
        have := Nat.dvd_gcd d2 d5
        simpa using this)
      exact orderOf_eq_one_iff.1 this
    have := orderOf_dvd_of_pow_eq_one this
    rw [hy] at this
    omega
  rw [hke, hk2]; norm_num

/-- Any two order-25 elements of `C(tGmat)` are conjugate in `C(tGmat)`. -/
theorem cgen_order25_conj {y y' : ↥(cent tGmat)} (hy : orderOf y = 25) (hy' : orderOf y' = 25) :
    ∃ c : ↥(cent tGmat), c * y * c⁻¹ = y' := by
  obtain ⟨cb, hcb⟩ := isConj_iff.1
    (CFSG.LeanEval.Ore.BFive.B_order25_conj (orderOf_πB_of_order25 hy)
      (orderOf_πB_of_order25 hy'))
  obtain ⟨c, rfl⟩ := πB_surj cb
  refine ⟨c, ?_⟩
  have hu : orderOf (c * y * c⁻¹) = 25 := by
    have : c * y * c⁻¹ = (MulAut.conj c) y := by simp [MulAut.conj_apply]
    rw [this, MulEquiv.orderOf_eq, hy]
  have hker : c * y * c⁻¹ * y'⁻¹ ∈ πB.ker := by
    rw [MonoidHom.mem_ker]; simp only [map_mul, map_inv]; rw [hcb]; simp
  rw [πB_ker] at hker
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hker
  have hn' : c * y * c⁻¹ = tC ^ n * y' := by
    have : tC ^ n = c * y * c⁻¹ * y'⁻¹ := hn
    rw [this]; group
  have hcomm : Commute (tC ^ n) y' := (Commute.zpow_right (show Commute y' tC from tC_central y') n).symm
  have h25 : (c * y * c⁻¹) ^ 25 = 1 := by rw [← hu]; exact pow_orderOf_eq_one _
  have h25' : y' ^ 25 = 1 := hy' ▸ pow_orderOf_eq_one y'
  rw [hn', hcomm.mul_pow, h25', mul_one, ← zpow_natCast, ← zpow_mul] at h25
  have e : tC ^ (n * (25 : ℕ)) = tC ^ n := by
    have : n * ((25 : ℕ) : ℤ) = n + 2 * (12 * n) := by push_cast; ring
    have h2 : tC ^ (2 : ℤ) = 1 := by rw [zpow_ofNat]; exact tC_sq
    rw [this, zpow_add, zpow_mul, h2, one_zpow, mul_one]
  rw [e] at h25
  rw [hn', h25, one_mul]

/-- The cover for 50a: any two elements of order 25 of `C(tGmat)` are `C(tGmat)`-conjugate. -/
theorem cgen_cover25 {y0 : Gmat} (hy0c : y0 ∈ Subgroup.centralizer ({tGmat} : Set Gmat))
    (hy0 : orderOf y0 = 25) :
    ∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 25 →
      ∃ x ∈ Subgroup.centralizer ({tGmat} : Set Gmat), x * y * x⁻¹ = y0 := by
  intro y hyc hy
  obtain ⟨c, hc⟩ := cgen_order25_conj (y := ⟨y, hyc⟩) (y' := ⟨y0, hy0c⟩)
    (by rw [Subgroup.orderOf_mk]; exact hy) (by rw [Subgroup.orderOf_mk]; exact hy0)
  exact ⟨c.1, c.2, congrArg Subtype.val hc⟩

end CFSG.LeanEval.Ore.BM
