module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import CFSG.HardMathSupport.Dickson.BMRows.M11Shape

/-!
# M 5B row, piece P1a: every element of `Gmat` whose order is divisible by `11` has a good root

If `11 ∣ ord g`, then `g ^ (ord g / 11)` has order `11`; by the ATLAS classification (Wilson, *The Finite Simple Groups*, §5) the Monster has a single class of elements of order 11 (`11A`), so this power is conjugate to `t11`, which is the `GoodRoot` condition. The class fact is supplied by `M11Shape`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.FiveBPrime

open CFSG.Monster.Generated CFSG.Blueprint CFSG.Open
open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.AGLEmbedding.Norton.Gen11
open CFSG.HardMathSupport.Dickson.BMRows.M11
open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterElevenLocal

/-- If `11 ∣ ord g` then `g` has a `GoodRoot`: a power of order `11`, conjugate to `t11`. -/
theorem goodRoot_of_eleven_dvd (g : Gmat) (h : 11 ∣ orderOf g) : GoodRoot g := by
  have hpos : 0 < orderOf g := orderOf_pos g
  have hk0 : orderOf g / 11 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hpos h) (by norm_num)).ne'
  have hd : orderOf (g ^ (orderOf g / 11)) = 11 := by
    rw [orderOf_pow_of_dvd hk0 (Nat.div_dvd_of_dvd h)]
    exact Nat.div_div_self h hpos.ne'
  obtain ⟨c, j, hkc, hj1⟩ := exists_conj_pow_x11 hd
  have h11 : orderOf (gw gen11W0) = 11 := orderOf_x11
  have hj : ¬ 11 ∣ j := by
    rintro ⟨m, rfl⟩
    apply hj1
    rw [pow_mul, ← h11, pow_orderOf_eq_one, one_pow]
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 11)).2 hj).symm (by norm_num)
  have hxm : gw gen11W0 ^ (j * m) = gw gen11W0 := by
    rw [← pow_mod_orderOf, h11, hm.2, pow_one]
  have ht : (g ^ (orderOf g / 11)) ^ m = c * gw gen11W0 * c⁻¹ := by
    rw [hkc, conj_pow, ← pow_mul, hxm]
  have hx1 : gw gen11W0 ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at h11
    omega
  refine ⟨(g ^ (orderOf g / 11)) ^ m,
    Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _) _, ?_,
    Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  · rw [ht]
    intro h1
    apply hx1
    have := congrArg (fun z => c⁻¹ * z * c) h1
    simpa [mul_assoc] using this
  · rw [ht]
    exact isConj_iff.2 ⟨c, by rfl⟩

end CFSG.LeanEval.Ore.M.FiveBPrime
