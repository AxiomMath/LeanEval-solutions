module

public import LeanEval.Ore.Sporadic.MLoc.L5B.Helpers
public import LeanEval.Ore.Sporadic.MLoc.L5B.Rational
public import LeanEval.Ore.Sporadic.MLoc.L5B.Inputs

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 4000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

namespace CFSG.LeanEval.Ore.M.L5B

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint
  CFSG.LeanEval.Ore.BM CFSG.Monster.B CFSG.HardMathSupport.Dickson.I271

/-! ### elements of order 5 of a cyclic group -/

/-- If `5 ∣ ord g`, any `v ∈ ⟨g⟩` with `v ^ 5 = 1` lies in `⟨g ^ (ord g / 5)⟩`. -/
theorem mem_zpowers_root {g v : Gmat} (h5 : 5 ∣ orderOf g) (hv : v ∈ Subgroup.zpowers g)
    (hv5 : v ^ 5 = 1) : v ∈ Subgroup.zpowers (g ^ (orderOf g / 5)) := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hv
  obtain ⟨e, he⟩ := h5
  have he' : orderOf g / 5 = e := by omega
  have h1 : g ^ (n * 5) = 1 := by rw [zpow_mul, hn]; exact_mod_cast hv5
  have h2 : ((orderOf g : ℕ) : ℤ) ∣ n * 5 := orderOf_dvd_iff_zpow_eq_one.2 h1
  rw [he] at h2
  have h3 : (e : ℤ) ∣ n := by
    obtain ⟨c, hc⟩ := h2
    refine ⟨c, ?_⟩
    push_cast at hc
    linarith
  obtain ⟨c, hc⟩ := h3
  refine Subgroup.mem_zpowers_iff.2 ⟨c, ?_⟩
  rw [he', ← zpow_natCast, ← zpow_mul, ← hc, hn]

/-- If `5 ∣ ord g` and `u ∈ ⟨g⟩` has order 5, then `⟨u⟩ = ⟨g ^ (ord g / 5)⟩`. -/
theorem zpowers_eq_root {g u : Gmat} (h5 : 5 ∣ orderOf g) (hu : u ∈ Subgroup.zpowers g)
    (hu5 : orderOf u = 5) : Subgroup.zpowers u = Subgroup.zpowers (g ^ (orderOf g / 5)) := by
  haveI : Finite Gmat := finite_Gmat
  have hz : orderOf (g ^ (orderOf g / 5)) = 5 := (root_spec (by norm_num) h5).2.1
  have hle : Subgroup.zpowers u ≤ Subgroup.zpowers (g ^ (orderOf g / 5)) := by
    rw [Subgroup.zpowers_le]
    exact mem_zpowers_root h5 hu (by rw [← hu5]; exact pow_orderOf_eq_one u)
  apply Subgroup.eq_of_le_of_card_ge hle
  rw [Nat.card_zpowers, Nat.card_zpowers, hu5, hz]

/-- two elements of order 5 in the same cyclic group are powers of each other -/
theorem exists_pow_of_order5 {g u v : Gmat} (h5 : 5 ∣ orderOf g) (hu : u ∈ Subgroup.zpowers g)
    (hv : v ∈ Subgroup.zpowers g) (hu5 : orderOf u = 5) (hv5 : orderOf v = 5) :
    ∃ m : ℕ, u ^ m = v := by
  haveI : Finite Gmat := finite_Gmat
  have e1 := zpowers_eq_root h5 hu hu5
  have e2 := zpowers_eq_root h5 hv hv5
  have : v ∈ Subgroup.zpowers u := by
    rw [e1, ← e2]; exact Subgroup.mem_zpowers v
  obtain ⟨m, hm⟩ := (mem_powers_iff_mem_zpowers (x := u) (y := v)).2 this |> fun h => h
  exact ⟨m, hm⟩

end CFSG.LeanEval.Ore.M.L5B
