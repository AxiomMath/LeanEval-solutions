module

public import LeanEval.Ore.Sporadic.MLoc.CgenCent
public import LeanEval.Ore.Sporadic.MLoc.CgenRows
public import LeanEval.Ore.Sporadic.Local.CycSylDih
public import LeanEval.Ore.Sporadic.MLoc.CgW.P23Facts
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat

/-!
# `CgLp 23 ∅`

`X` of order 46 commuting with `tGmat`, with `u = X ^ 23` a `2B` involution `≠ tGmat`, `y0 = X ^ 2`
of order 23.  The centraliser `C_C(y)` has order `92 = 4 · 23` and `⟨y t⟩` has index 2 in it, so
every `g` with `23 ∣ o` commutes with a conjugate of `u`, a `2B` involution: `g` is conjugate into
`Hmat`, contradicting `NoHmatConj`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint
  CFSG.Open CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P23

set_option maxRecDepth 100000 in
theorem cgLp23 [Finite NativeSporadic.B]
    (hB : ∀ s : NativeSporadic.B, orderOf s = 23 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 46) : CgLp 23 ∅ := by
  intro g hC hd
  exfalso
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨hg, hn, -⟩ := hC
  have hXc : X ∈ cent tGmat := Subgroup.mem_centralizer_singleton_iff.2 X_comm
  have hpowc : ∀ k : ℕ, X ^ k ∈ cent tGmat := fun k => Subgroup.pow_mem _ hXc k
  let tC : ↥(cent tGmat) := ⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
  let y0 : ↥(cent tGmat) := ⟨X ^ 2, hpowc 2⟩
  let u : ↥(cent tGmat) := ⟨X ^ 23, hpowc 23⟩
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have hy0o : orderOf y0 = 23 := by
    rw [Subgroup.orderOf_mk]
    apply orderOf_eq_prime
    · rw [← pow_mul, show 2 * 23 = 46 by norm_num, X_pow]
    · exact X_sq_ne_one
  have hcard : Nat.card ↥(cent tGmat) = 2 * monsterBabyOrder :=
    CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat.natCard_centralizer_tGmat
  have hdvd : 23 ∣ Nat.card ↥(cent tGmat) := by rw [hcard]; decide +kernel
  have hnd : ¬ 23 ^ 2 ∣ Nat.card ↥(cent tGmat) := by rw [hcard]; decide +kernel
  have ht : orderOf tC = 2 := by rw [Subgroup.orderOf_mk]; exact orderOf_tGmat
  have htc : ∀ c : ↥(cent tGmat), c * tC = tC * c := fun c =>
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 c.2)
  have hu2 : u * u = 1 := Subtype.ext (by
    show X ^ 23 * X ^ 23 = 1
    rw [← pow_add, show 23 + 23 = 46 by norm_num, X_pow])
  have hut : u ≠ tC := fun h => X_half_ne_t (congrArg Subtype.val h)
  have hu1 : u ≠ 1 := fun h => X_half_ne_one (congrArg Subtype.val h)
  have huy : u * y0 = y0 * u := Subtype.ext (by
    show X ^ 23 * X ^ 2 = X ^ 2 * X ^ 23
    rw [← pow_add, ← pow_add, add_comm])
  have hZ := hZ_of_B (p := 23) (N := 46) (by norm_num) (by norm_num) hB
  obtain ⟨c, hc⟩ := cyc_syl_comm (C := ↥(cent tGmat)) (p := 23) (by norm_num) (by norm_num) tC y0 u
    ht htc hy0o hu2 hut hu1 huy hdvd hnd (fun y hy => by have := hZ y hy; omega) ⟨g, hg⟩
    (by rw [Subgroup.orderOf_mk]; exact hd)
  have hcomm : (c.1 * X ^ 23 * c.1⁻¹) * g = g * (c.1 * X ^ 23 * c.1⁻¹) := congrArg Subtype.val hc
  obtain ⟨d0, hd0⟩ := isConj_iff.1 X_half_2B
  -- c.1 * X^23 * c.1⁻¹ = (c.1 * d0) * xGmat * (c.1 * d0)⁻¹
  set e : Gmat := c.1 * d0 with he
  have hue : e * xGmat * e⁻¹ = c.1 * X ^ 23 * c.1⁻¹ := by
    rw [he, mul_inv_rev]; calc c.1 * d0 * xGmat * (d0⁻¹ * c.1⁻¹)
        = c.1 * (d0 * xGmat * d0⁻¹) * c.1⁻¹ := by group
      _ = _ := by rw [hd0]
  rw [← hue] at hcomm
  apply hn e⁻¹
  apply cent_xGmat_le_HmatG'
  rw [Subgroup.mem_centralizer_singleton_iff]
  calc e⁻¹ * g * e⁻¹⁻¹ * xGmat = e⁻¹ * (g * (e * xGmat * e⁻¹)) * e := by group
    _ = e⁻¹ * ((e * xGmat * e⁻¹) * g) * e := by rw [hcomm]
    _ = xGmat * (e⁻¹ * g * e⁻¹⁻¹) := by group

end CFSG.LeanEval.Ore.M
