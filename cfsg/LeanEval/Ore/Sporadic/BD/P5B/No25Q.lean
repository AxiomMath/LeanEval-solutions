module

public import LeanEval.Ore.Sporadic.MLoc.C5B.J.Core5
public import LeanEval.Ore.Sporadic.BD.P5B.No25Gen

/-!
# `Q = O₅(C(z))` has exponent `5`

For a `HeisData` with `qᵢ⁵ = 1` the group `Qfull D` (the preimage of `Q/Z`) has exponent `5`: its
commutators lie in the central group `⟨z⟩` of order `5`, so `x ↦ x⁵` is multiplicative on it.
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

open HeisData CFSG.LeanEval.Ore.BD.P5B

variable {G : Type*} [Group G] [Finite G] (D : HeisData G)

theorem Qfull_comm_mem {x y : G} (hx : x ∈ Qfull D) (hy : y ∈ Qfull D) :
    y * x * (x * y)⁻¹ ∈ Subgroup.zpowers D.z := by
  rw [← QuotientGroup.ker_mk' (Subgroup.zpowers D.z)]
  have h := Qb_comm (D := D) (piQ D x) (piQ D y) hx hy
  show piQ D (y * x * (x * y)⁻¹) = 1
  rw [map_mul, map_mul, map_inv, map_mul, h]; group

theorem Qfull_le_Qsub : Qfull D ≤ Qsub D := by
  intro q hq
  have h1 : Qb (pq D) ≤ (Qsub D).map (piQ D) := by
    unfold Qb
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨D.q i, Subgroup.subset_closure (Or.inl ⟨i, rfl⟩), rfl⟩
  obtain ⟨q', hq', e⟩ := h1 (show piQ D q ∈ Qb (pq D) from hq)
  have : q'⁻¹ * q ∈ Subgroup.zpowers D.z := by
    rw [← QuotientGroup.ker_mk' (Subgroup.zpowers D.z)]
    show piQ D (q'⁻¹ * q) = 1
    rw [map_mul, map_inv, e]; group
  have hz : D.z ∈ Qsub D := Subgroup.subset_closure (Or.inr rfl)
  have h2 : q'⁻¹ * q ∈ Qsub D := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 this
    rw [← hk]; exact Subgroup.zpow_mem _ hz _
  have := (Qsub D).mul_mem hq' h2
  simpa using this

/-- `Q` has exponent `5` once the generators `qᵢ` have order dividing `5`. -/
theorem pow_five_of_mem_Qfull (hs : ∀ i, D.q i ^ 5 = 1) : ∀ q ∈ Qfull D, q ^ 5 = 1 := by
  intro q hq
  have hq' := Qfull_le_Qsub D hq
  have main : ∀ x ∈ Qsub D, x ^ 5 = 1 := by
    intro x hx
    refine Subgroup.closure_induction (p := fun x _ => x ^ 5 = 1) ?_ ?_ ?_ ?_ hx
    · rintro x (⟨i, rfl⟩ | rfl)
      · exact hs i
      · exact D.hz5
    · simp
    · intro x y hxm hym hx hy
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
        (Qfull_comm_mem D (Qsub_le_Qfull D hxm) (Qsub_le_Qfull D hym))
      have hd : ∀ g : G, g * D.z ^ k = D.z ^ k * g := fun g =>
        (Commute.zpow_right (show Commute g D.z from D.hzc g) k).eq
      have h : y * x = D.z ^ k * (x * y) := by
        rw [hk]; group
      have h5 := mul_pow_of_central_comm hd h 5
      have h5z : (D.z ^ k) ^ 5 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, D.hz5, one_zpow]
      have hzk : (D.z ^ k) ^ (Nat.choose 5 2) = 1 := by
        rw [show Nat.choose 5 2 = 5 * 2 by decide, pow_mul, h5z, one_pow]
      rw [h5, hzk, hx, hy]; simp
    · intro x _ hx
      rw [inv_pow, hx, inv_one]
  exact main q hq'

end CFSG.LeanEval.Ore.M.C5B
