module

public import LeanEval.Ore.Sporadic.M3B.Core

/-!
# L3B piece 3b (ii): `Q` has exponent `3`

In a group, if `d` commutes with `g, h`, `d^3 = 1` and `h g = g h d`, then `(g h)^3 = g^3 h^3`.
`Q = ⟨tbq i⟩` has generators of order 3 and commutators in `⟨tbw⟩` (order 3, central), so
`q^3 = 1` for all `q ∈ Q`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned

/-- If `h g = g h d` with `d` commuting with `g, h` and `d³ = 1`, then `(g h)³ = g³ h³`. -/
theorem cube_mul_of_comm {G : Type*} [Group G] {g h d : G} (e : h * g = g * h * d)
    (hdg : d * g = g * d) (hdh : d * h = h * d) (hd3 : d * (d * d) = 1) :
    (g * h) ^ 3 = g ^ 3 * h ^ 3 := by
  calc (g * h) ^ 3 = (g * h) * (g * h) * (g * h) := by rw [pow_succ, pow_two]
    _ = g * (h * g) * h * (g * h) := by group
    _ = g * (g * h * d) * h * (g * h) := by rw [e]
    _ = g * g * h * (d * h) * (g * h) := by group
    _ = g * g * h * (h * d) * (g * h) := by rw [hdh]
    _ = g * g * (h * h) * (d * g) * h := by group
    _ = g * g * (h * h) * (g * d) * h := by rw [hdg]
    _ = g * g * h * (h * g) * d * h := by group
    _ = g * g * h * (g * h * d) * d * h := by rw [e]
    _ = g * g * (h * g) * h * (d * d) * h := by group
    _ = g * g * (g * h * d) * h * (d * d) * h := by rw [e]
    _ = g * g * g * h * (d * h) * (d * d) * h := by group
    _ = g * g * g * h * (h * d) * (d * d) * h := by rw [hdh]
    _ = g * g * g * h * h * (d * (d * d)) * h := by group
    _ = g * g * g * h * h * 1 * h := by rw [hd3]
    _ = g ^ 3 * h ^ 3 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- `Q = 3^{1+12}` has exponent `3`. -/
theorem QQ_pow3 : ∀ q ∈ QQ, q ^ 3 = 1 := by
  have hD := tbCommData
  have h3 : tbw ^ 3 = 1 := by rw [← hD.orderOf_z]; exact pow_orderOf_eq_one _
  intro q hq
  induction hq using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hD.pow_q i
  | one => simp
  | mul x y hx hy ihx ihy =>
    have hq := hD.quot_mem ⟨y, hy⟩ ⟨x, hx⟩
    have hdz : (x * y)⁻¹ * (y * x) ∈ Subgroup.zpowers tbw := Subgroup.mem_subgroupOf.mp hq
    set d := (x * y)⁻¹ * (y * x) with hd
    have hdx : x * d = d * x := hD.commute_of_mem hx hdz
    have hdy : y * d = d * y := hD.commute_of_mem hy hdz
    have e : y * x = x * y * d := (mul_inv_cancel_left (x * y) (y * x)).symm
    have hd3 : d * (d * d) = 1 := by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hdz
      have : d * (d * d) = d ^ 3 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [this, ← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h3, one_zpow]
    rw [cube_mul_of_comm e hdx.symm hdy.symm hd3, ihx, ihy, one_mul]
  | inv x hx ih => rw [inv_pow, ih, inv_one]

end CFSG.LeanEval.Ore.M3B
