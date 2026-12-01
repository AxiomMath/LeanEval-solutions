module

public import LeanEval.Ore.Sporadic.MLoc.L5B.Bridge

/-!
# `L5B`: the kernel of `π5`

Facts about `ker π5 = ⟨tC⟩`: its elements square to `1`, are central in `C(tGmat)`, and have no nontrivial element of order 5.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 4000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.M.L5B

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint
  CFSG.LeanEval.Ore.BM CFSG.Monster.B

/-- Elements of `ker π5` square to `1`. -/
theorem sq_eq_one_of_mem_ker {y : ↥(cent tGmat)} (h : y ∈ π5.ker) : y ^ 2 = 1 := by
  rw [π5_ker] at h
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h
  rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  change (tC ^ 2) ^ n = 1
  rw [tC_sq, one_zpow]

/-- Elements of `ker π5` are central in `C(tGmat)`. -/
theorem mem_ker_commute {y c : ↥(cent tGmat)} (h : y ∈ π5.ker) : Commute y c := by
  rw [π5_ker] at h
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h
  rw [← hn]
  exact (Commute.zpow_left (show Commute tC c from (tC_central c).symm) n)

/-- An element of `ker π5` with fifth power `1` is trivial. -/
theorem eq_one_of_ker_pow5 {y : ↥(cent tGmat)} (h : y ∈ π5.ker) (h5 : y ^ 5 = 1) : y = 1 := by
  have h2 := sq_eq_one_of_mem_ker h
  have d2 := orderOf_dvd_of_pow_eq_one h2
  have d5 := orderOf_dvd_of_pow_eq_one h5
  have : orderOf y = 1 := Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_gcd d2 d5)
  exact orderOf_eq_one_iff.1 this

/-- every element of order 5 of `C(tGmat)` commutes with a `2B` involution of `C(tGmat)` -/
theorem exists_twoB_comm {z : Gmat} (hz : z ∈ cent tGmat) (h5 : orderOf z = 5) :
    ∃ w : Gmat, IsConj xGmat w ∧ w ∈ cent tGmat ∧ w * z = z * w := by
  set zC : ↥(cent tGmat) := ⟨z, hz⟩ with hzC
  have hzo : orderOf zC = 5 := by rw [hzC, Subgroup.orderOf_mk]; exact h5
  have hz5 : zC ^ 5 = 1 := by rw [← hzo]; exact pow_orderOf_eq_one zC
  have hne : π5 zC ≠ 1 := by
    intro h
    have := eq_one_of_ker_pow5 (MonoidHom.mem_ker.2 h) hz5
    rw [this, orderOf_one] at hzo
    omega
  have hpz : (π5 zC) ^ 5 = 1 := by rw [← map_pow, hz5, map_one]
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ho5 : orderOf (π5 zC) = 5 := orderOf_eq_prime hpz hne
  obtain ⟨W, hW, hr, hWs⟩ := rankBCent_holds _ ho5
  obtain ⟨b, hb⟩ := (isConj_iff.1 ((isConj_phiB_xBar_of_rank hW hr).symm))
  obtain ⟨c0, hc0⟩ := π5_surj b
  set xGC : ↥(cent tGmat) := ⟨xGmat, xGmat_mem_cent⟩ with hxGC
  set w0 : ↥(cent tGmat) := c0 * xGC * c0⁻¹ with hw0
  have hπw : π5 w0 = W := by
    rw [hw0, map_mul, map_mul, map_inv, hc0, hxGC, π5_xG]; exact hb
  have hcomm : π5 w0 * π5 zC = π5 zC * π5 w0 := by
    rw [hπw]
    have := Subgroup.mem_centralizer_iff.1 hWs (π5 zC) (Set.mem_singleton _)
    exact this.symm
  set a : ↥(cent tGmat) := w0 * zC * w0⁻¹ * zC⁻¹ with ha
  have hak : a ∈ π5.ker := by
    rw [MonoidHom.mem_ker, ha]
    simp only [map_mul, map_inv]
    calc π5 w0 * π5 zC * (π5 w0)⁻¹ * (π5 zC)⁻¹
        = (π5 zC * π5 w0) * (π5 w0)⁻¹ * (π5 zC)⁻¹ := by rw [hcomm]
      _ = 1 := by group
  have hcz : Commute a zC := mem_ker_commute hak
  have e : w0 * zC * w0⁻¹ = a * zC := by rw [ha]; group
  have h5' : (a * zC) ^ 5 = 1 := by
    rw [← e]
    have : (w0 * zC * w0⁻¹) = (MulAut.conj w0) zC := by simp [MulAut.conj_apply]
    rw [this, ← map_pow, hz5, map_one]
  have ha5 : a ^ 5 = 1 := by
    rw [hcz.mul_pow, hz5, mul_one] at h5'
    exact h5'
  have ha1 : a = 1 := eq_one_of_ker_pow5 hak ha5
  rw [ha1, one_mul] at e
  refine ⟨w0.1, ?_, w0.2, ?_⟩
  · refine isConj_iff.2 ⟨c0.1, ?_⟩
    rw [hw0]; rfl
  · have := congrArg Subtype.val (show w0 * zC = zC * w0 by
      have : w0 * zC * w0⁻¹ = zC := e
      rw [mul_inv_eq_iff_eq_mul] at this
      exact this)
    exact this

end CFSG.LeanEval.Ore.M.L5B
