module

public import LeanEval.Ore.Sporadic.MLoc.L5B.Witness
public import LeanEval.Ore.Sporadic.BFive.Exp25
public import LeanEval.Ore.Sporadic.MLoc.CgenSplit
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMFiveNoCompK
public import CFSG.HardMathSupport.Dickson.Sec6.I1431SporAux.BMNo65
public import CFSG.Monster.Existence.TwoB

/-!
# `L5B` helpers

Small inclusion lemma: `C(xGmat) ≤ HmatG`, deduced from `map_cent_xGmat`.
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

/-- `C(xGmat)` is contained in the subgroup `HmatG`. -/
theorem cent_xGmat_le_HmatG' : Subgroup.centralizer ({xGmat} : Set Gmat) ≤ HmatG := by
  intro g hg
  have : g.1 ∈ (cent xGmat).map Gmat.subtype := ⟨g, hg, rfl⟩
  rw [map_cent_xGmat] at this
  exact Subgroup.mem_subgroupOf.2 this

/-- a `2B` involution commuting with `g` gives an `Hmat`-conjugate of `g` -/
theorem hmat_conj_of_twoB {g : Gmat} (h : ∃ w : Gmat, IsConj xGmat w ∧ w * g = g * w) :
    ∃ c : Gmat, c * g * c⁻¹ ∈ HmatG := by
  obtain ⟨w, hw, hc⟩ := h
  obtain ⟨d, hd⟩ := isConj_iff.1 hw
  refine ⟨d⁻¹, cent_xGmat_le_HmatG' ?_⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  symm
  have : d * xGmat * d⁻¹ * g = g * (d * xGmat * d⁻¹) := by rw [hd]; exact hc
  calc xGmat * (d⁻¹ * g * d⁻¹⁻¹) = d⁻¹ * (d * xGmat * d⁻¹ * g) * d := by group
    _ = d⁻¹ * (g * (d * xGmat * d⁻¹)) * d := by rw [this]
    _ = d⁻¹ * g * d⁻¹⁻¹ * xGmat := by group

/-- the bridge preserves the order of odd-order elements -/
theorem orderOf_π5_odd {u : ↥(cent tGmat)} (hu : Odd (orderOf u)) : orderOf (π5 u) = orderOf u := by
  have key : ∀ k : ℕ, (π5 u) ^ k = 1 → u ^ k = 1 := by
    intro k hk
    have hker : u ^ k ∈ π5.ker := by rw [MonoidHom.mem_ker, map_pow]; exact hk
    have h2 := sq_eq_one_of_mem_ker hker
    have d2 := orderOf_dvd_of_pow_eq_one h2
    have d1 : orderOf (u ^ k) ∣ orderOf u := orderOf_pow_dvd k
    have : orderOf (u ^ k) = 1 := by
      apply Nat.eq_one_of_dvd_one
      have := Nat.dvd_gcd d2 d1
      have hg : Nat.gcd 2 (orderOf u) = 1 := by
        have hnd : ¬ 2 ∣ orderOf u := by obtain ⟨m, hm⟩ := hu; omega
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hnd
      rwa [hg] at this
    exact orderOf_eq_one_iff.1 this
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  · exact orderOf_dvd_of_pow_eq_one (key _ (pow_orderOf_eq_one _))

end CFSG.LeanEval.Ore.M.L5B
