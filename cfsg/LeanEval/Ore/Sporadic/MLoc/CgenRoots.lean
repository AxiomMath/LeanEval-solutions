module

public import LeanEval.Ore.Sporadic.MLoc.CgenSplit
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat
public import CFSG.HardMathSupport.Dickson.BMRows.M11Shape

/-!
# `CgenClassif` root lemmas owned by c5111ca2: `CgL0`, `CgL11`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open

theorem cgL0 : CgL0 :=
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat.natCard_centralizer_tGmat

/-- no candidate has order divisible by 11: a power of an order-11 root is conjugate to `t11` -/
theorem cgL11 : CgL11 := by
  intro g hC h11
  obtain ⟨hm, ho, h1⟩ := root_spec (by norm_num : (11 : ℕ).Prime) h11
  set y := g ^ (orderOf g / 11) with hy
  obtain ⟨a, j, hj, hj1⟩ := CFSG.HardMathSupport.Dickson.BMRows.M11.exists_conj_pow_x11 ho
  have hx : orderOf t11 = 11 := CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterElevenLocal.orderOf_x11
  have hj' : y = a * t11 ^ j * a⁻¹ := hj
  have hj1' : t11 ^ j ≠ 1 := hj1
  have h11p : t11 ^ 11 = 1 := by rw [← hx]; exact pow_orderOf_eq_one _
  have hj11 : ¬ 11 ∣ j := by
    intro hd
    apply hj1'
    obtain ⟨m, rfl⟩ := hd
    rw [pow_mul, h11p, one_pow]
  have hcop : Nat.Coprime j 11 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : (11 : ℕ).Prime)).2 hj11).symm
  have hs : (j * j ^ 9) % 11 = 1 := by
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime (by norm_num : (11 : ℕ).Prime)] at h
    have : j * j ^ 9 = j ^ (11 - 1) := by rw [← pow_succ']
    rw [this]; exact h
  set s := j ^ 9
  have hXs : (t11 ^ j) ^ s = t11 := by
    rw [← pow_mul, ← pow_mod_orderOf, hx, hs, pow_one]
  have hts : y ^ s = a * t11 * a⁻¹ := by
    rw [hj', conj_pow, hXs]
  refine hC.2.2.1 ⟨y ^ s, Subgroup.pow_mem _ hm _, ?_, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  · rw [hts]; intro h
    have : t11 = 1 := by
      have := congrArg (fun x => a⁻¹ * x * a) h
      simpa [mul_assoc] using this
    rw [this, orderOf_one] at hx; omega
  · exact isConj_iff.2 ⟨a, hts.symm⟩

end CFSG.LeanEval.Ore.M
