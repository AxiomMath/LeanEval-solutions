module

public import LeanEval.Ore.Sporadic.MLoc.Good3A.Cover39B
public import LeanEval.Ore.Sporadic.MLoc.ResidualB
public import LeanEval.Ore.Sporadic.BFive.Lift50

/-!
# Order-39 elements of `C(tGmat) ≅ 2.B` form one class

In `B`: the Sylow-13 subgroup has order 13, `N(13)` acts as the full automorphism group, and
`C_B(13A) = 13 × S₄` (order 312); hence all elements of order 39 are conjugate.  Lifted to
`C(tGmat)` through `πB` (kernel of order 2, odd order elements).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.BM

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint
  CFSG.Blueprint.NativeSporadic

/-- All elements of order 39 of the Baby Monster are conjugate. -/
theorem B_order39_conj {s s' : B} (hs : orderOf s = 39) (hs' : orderOf s' = 39) : IsConj s s' := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  obtain ⟨ht, hx, h1, h2, h3, b12, b23, c13, n13, t1, t2, t3, -⟩ := Slp13.B13_data
  have D : Cover39.Data Slp13.tB Slp13.xB Slp13.s1B Slp13.s2B Slp13.s3B :=
    ⟨ht, hx, h1, h2, h3, b12, b23, c13, n13, t1, t2, t3⟩
  exact D.order39_conj (by rw [card_B]; decide +kernel) (by rw [card_B]; decide +kernel)
    (B13_card_centralizer_le_all _ ht) hs hs'

theorem orderOf_πB_of_order39 {y : ↥(cent tGmat)} (hy : orderOf y = 39) :
    orderOf (πB y) = 39 := by
  have hd : orderOf (πB y) ∣ 39 := hy ▸ orderOf_map_dvd πB y
  have hker : y ^ orderOf (πB y) ∈ πB.ker := by
    rw [MonoidHom.mem_ker, map_pow, pow_orderOf_eq_one]
  rw [πB_ker] at hker
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hker
  have hsq : (y ^ orderOf (πB y)) ^ 2 = 1 := by
    rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    change (tC ^ 2) ^ n = 1
    rw [tC_sq, one_zpow]
  have hodd : (y ^ orderOf (πB y)) ^ 39 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ← hy, pow_orderOf_eq_one, one_pow]
  have h1 : y ^ orderOf (πB y) = 1 := by
    have d2 := orderOf_dvd_of_pow_eq_one hsq
    have d39 := orderOf_dvd_of_pow_eq_one hodd
    have : orderOf (y ^ orderOf (πB y)) = 1 := Nat.eq_one_of_dvd_one (by
      have := Nat.dvd_gcd d2 d39
      simpa using this)
    exact orderOf_eq_one_iff.1 this
  have := orderOf_dvd_of_pow_eq_one h1
  rw [hy] at this
  exact Nat.dvd_antisymm hd this

theorem cgen_order39_conj {y y' : ↥(cent tGmat)} (hy : orderOf y = 39) (hy' : orderOf y' = 39) :
    ∃ c : ↥(cent tGmat), c * y * c⁻¹ = y' := by
  obtain ⟨cb, hcb⟩ := isConj_iff.1
    (B_order39_conj (orderOf_πB_of_order39 hy) (orderOf_πB_of_order39 hy'))
  obtain ⟨c, rfl⟩ := πB_surj cb
  refine ⟨c, ?_⟩
  have hu : orderOf (c * y * c⁻¹) = 39 := by
    have : c * y * c⁻¹ = (MulAut.conj c) y := by simp [MulAut.conj_apply]
    rw [this, MulEquiv.orderOf_eq, hy]
  have hker : c * y * c⁻¹ * y'⁻¹ ∈ πB.ker := by
    rw [MonoidHom.mem_ker]; simp only [map_mul, map_inv]; rw [hcb]; simp
  rw [πB_ker] at hker
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hker
  have hn' : c * y * c⁻¹ = tC ^ n * y' := by
    have : tC ^ n = c * y * c⁻¹ * y'⁻¹ := hn
    rw [this]; group
  have hcomm : Commute (tC ^ n) y' :=
    (Commute.zpow_right (show Commute y' tC from tC_central y') n).symm
  have h39 : (c * y * c⁻¹) ^ 39 = 1 := by rw [← hu]; exact pow_orderOf_eq_one _
  have h39' : y' ^ 39 = 1 := hy' ▸ pow_orderOf_eq_one y'
  rw [hn', hcomm.mul_pow, h39', mul_one, ← zpow_natCast, ← zpow_mul] at h39
  have e : tC ^ (n * (39 : ℕ)) = tC ^ n := by
    have : n * ((39 : ℕ) : ℤ) = n + 2 * (19 * n) := by push_cast; ring
    have h2 : tC ^ (2 : ℤ) = 1 := by rw [zpow_ofNat]; exact tC_sq
    rw [this, zpow_add, zpow_mul, h2, one_zpow, mul_one]
  rw [e] at h39
  rw [hn', h39, one_mul]

/-- Any two elements of order 39 of `C(tGmat)` are `C(tGmat)`-conjugate. -/
theorem cgen_cover39 : ∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 39 →
    ∀ y' ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y' = 39 →
    ∃ x ∈ Subgroup.centralizer ({tGmat} : Set Gmat), x * y * x⁻¹ = y' := by
  intro y hyc hy y' hyc' hy'
  obtain ⟨c, hc⟩ := cgen_order39_conj (y := ⟨y, hyc⟩) (y' := ⟨y', hyc'⟩)
    (by rw [Subgroup.orderOf_mk]; exact hy) (by rw [Subgroup.orderOf_mk]; exact hy')
  exact ⟨c.1, c.2, congrArg Subtype.val hc⟩

end CFSG.LeanEval.Ore.BM
