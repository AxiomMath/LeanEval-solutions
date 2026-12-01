module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Tactic.Group

/-!
# Lifting conjugacy of elements of order 7 through a central quotient by a subgroup of order 3
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

/-- If `z` is central of order 3 in `M` and `σ, σ'` have order 7 with `c · σ̄' · c⁻¹ = σ̄^i` in `M/⟨z⟩`,
then `σ'` is conjugate to `σ^i` in `M`. -/
theorem lift_conj_seven {M : Type*} [Group M] (z : M) [(Subgroup.zpowers z).Normal]
    (hz3 : orderOf z = 3) (hzc : ∀ y : M, y * z = z * y) {σ σ' : M} (hσ : orderOf σ = 7)
    (hσ' : orderOf σ' = 7) (c : M ⧸ Subgroup.zpowers z) (i : ℕ)
    (h : c * (σ' : M ⧸ Subgroup.zpowers z) * c⁻¹ = (σ : M ⧸ Subgroup.zpowers z) ^ i) :
    ∃ m : M, m * σ' * m⁻¹ = σ ^ i := by
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨m, ?_⟩
  have h1 : ((m * σ' * m⁻¹ : M) : M ⧸ Subgroup.zpowers z) = ((σ ^ i : M) : M ⧸ Subgroup.zpowers z) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow]
    exact h
  rw [QuotientGroup.eq] at h1
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h1
  -- hj : z ^ j = (σ^i)⁻¹ * (m σ' m⁻¹)
  set a := σ ^ i with ha
  set b := m * σ' * m⁻¹ with hb
  have hbeq : b = a * z ^ (-j) := by
    have : a = b * z ^ j := by rw [hj]; group
    rw [zpow_neg]; rw [this]; group
  have hs7 : σ ^ 7 = 1 := by rw [← hσ]; exact pow_orderOf_eq_one σ
  have ha7 : a ^ 7 = 1 := by rw [ha, ← pow_mul, mul_comm, pow_mul, hs7, one_pow]
  have hs7' : σ' ^ 7 = 1 := by rw [← hσ']; exact pow_orderOf_eq_one σ'
  have hb7 : b ^ 7 = 1 := by
    rw [hb, conj_pow, hs7', mul_one, mul_inv_cancel]
  have hcomm : Commute a (z ^ (-j)) := Commute.zpow_right (show Commute a z from (hzc a)) (-j)
  have h3 : z ^ 3 = 1 := by rw [← hz3]; exact pow_orderOf_eq_one z
  have hzj : (z ^ (-j)) ^ 7 = 1 := by
    have h77 : b ^ 7 = (a * z ^ (-j)) ^ 7 := by rw [← hbeq]
    rw [hb7, hcomm.mul_pow, ha7, one_mul] at h77
    exact h77.symm
  have hz7 : (z ^ (-j)) ^ 3 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h3, one_zpow]
  have hzj1 : z ^ (-j) = 1 := by
    have h7 : orderOf (z ^ (-j)) ∣ 7 := orderOf_dvd_of_pow_eq_one hzj
    have h3' : orderOf (z ^ (-j)) ∣ 3 := orderOf_dvd_of_pow_eq_one hz7
    have : orderOf (z ^ (-j)) ∣ Nat.gcd 7 3 := Nat.dvd_gcd h7 h3'
    have h1' : orderOf (z ^ (-j)) = 1 := by simpa using this
    exact orderOf_eq_one_iff.1 h1'
  rw [hbeq, hzj1, mul_one]

end CFSG.LeanEval.Ore.LyR3
