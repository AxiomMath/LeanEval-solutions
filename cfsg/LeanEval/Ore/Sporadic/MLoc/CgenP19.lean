module

public import LeanEval.Ore.Sporadic.MLoc.CgenCent
public import LeanEval.Ore.Sporadic.Local.CycSylDih
public import LeanEval.Ore.Sporadic.MLoc.CgW.P19Facts
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat
public import LeanEval.Ore.Sporadic.MLoc.CgW.P19Facts

/-!
# `CgLp 19 {19, 38}`

`C = C(tGmat)`, `|C_C(y)| ≤ 76` (B-level hypothesis `|C_B| ≤ 38`), a fixed `X` of order 38
commuting with `tGmat` with `X ^ 19 ∉ {1, tGmat}` gives a second involution `u = X ^ 19` commuting
with `y0 = X ^ 20`; then `cyc_syl_dih` applies.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint
  CFSG.Open CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P19

set_option maxRecDepth 100000 in
theorem cgLp19 [Finite NativeSporadic.B]
    (hB : ∀ s : NativeSporadic.B, orderOf s = 19 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 38) : CgLp 19 {19, 38} := by
  intro g hC hd
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨hg, -⟩ := hC
  have hXc : X ∈ cent tGmat := Subgroup.mem_centralizer_singleton_iff.2 X_comm
  have hpowc : ∀ k : ℕ, X ^ k ∈ cent tGmat := fun k => Subgroup.pow_mem _ hXc k
  let tC : ↥(cent tGmat) := ⟨tGmat, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
  let y0 : ↥(cent tGmat) := ⟨X ^ 20, hpowc 20⟩
  let u : ↥(cent tGmat) := ⟨X ^ 19, hpowc 19⟩
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hy0o : orderOf y0 = 19 := by
    rw [Subgroup.orderOf_mk]
    apply orderOf_eq_prime
    · rw [← pow_mul, show 20 * 19 = 38 * 10 by norm_num, pow_mul, X_pow, one_pow]
    · intro h
      apply X_sq_ne_one
      have h40 : X ^ 40 = 1 := by rw [show 40 = 20 * 2 by norm_num, pow_mul, h, one_pow]
      have : X ^ 40 = X ^ 2 * X ^ 38 := by rw [← pow_add]
      rw [this, X_pow, mul_one] at h40
      exact h40
  have hcard : Nat.card ↥(cent tGmat) = 2 * monsterBabyOrder :=
    CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat.natCard_centralizer_tGmat
  have hdvd : 19 ∣ Nat.card ↥(cent tGmat) := by rw [hcard]; decide +kernel
  have hnd : ¬ 19 ^ 2 ∣ Nat.card ↥(cent tGmat) := by rw [hcard]; decide +kernel
  have ht : orderOf tC = 2 := by rw [Subgroup.orderOf_mk]; exact orderOf_tGmat
  have htc : ∀ c : ↥(cent tGmat), c * tC = tC * c := fun c =>
    Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 c.2)
  have hu2 : u * u = 1 := Subtype.ext (by
    show X ^ 19 * X ^ 19 = 1
    rw [← pow_add, show 19 + 19 = 38 by norm_num, X_pow])
  have hut : u ≠ tC := fun h => X_half_ne_t (congrArg Subtype.val h)
  have hu1 : u ≠ 1 := fun h => X_half_ne_one (congrArg Subtype.val h)
  have huy : u * y0 = y0 * u := Subtype.ext (by
    show X ^ 19 * X ^ 20 = X ^ 20 * X ^ 19
    rw [← pow_add, ← pow_add, add_comm])
  have hZ := hZ_of_B (p := 19) (N := 38) (by norm_num) (by norm_num) hB
  have key := cyc_syl_dih (C := ↥(cent tGmat)) (p := 19) (by norm_num) (by norm_num) tC y0 u ht
    htc hy0o hu2 hut hu1 huy hdvd hnd (fun y hy => by have := hZ y hy; omega) ⟨g, hg⟩
    (by rw [Subgroup.orderOf_mk]; exact hd)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases key with h | h
  · left; rwa [Subgroup.orderOf_mk] at h
  · right; rw [Subgroup.orderOf_mk] at h; omega

end CFSG.LeanEval.Ore.M
