module

public import LeanEval.Ore.Sporadic.MLoc.BurnsideComm
public import CFSG.Monster.SteinbergMBXGeneratedPerfectCover
public import CFSG.Monster.Tri.GmatF1Type
public import CFSG.Monster.Generated.FiniteSimple
public import CFSG.YGroups.Y443.Tri.Finiteness
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThirteenFinal

/-!
# The "free" rows of `H_Cgen`: primes `p ∥ |M|` and `13 ∥ |2.B|`

* `M_cgen_17/19/31/47`: elements of order `p` in the Monster are commutators (Burnside, `M` simple).
* `H_Cgen_13`: elements of order `13` of `C(2A) = Cgen ≅ 2.B` are commutators in `M`
  (`Cgen` is perfect: `short_centralizer_generated_perfect_cover`, and `13 ∥ |Cgen|`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Generated CFSG.Open CFSG.Monster.Existence
open scoped commutatorElement

theorem monsterOrder_factorization_one {p : ℕ} (hp : p.Prime) (hd : p ∣ monsterOrder)
    (hm : ¬ p ∣ monsterOrder / p) : (Nat.card Gmat).factorization p = 1 := by
  rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
  exact factorization_eq_one_of_mul hp (Nat.mul_div_cancel' hd).symm hm

theorem Gmat_perfect : commutator Gmat = ⊤ := by
  obtain ⟨hnt, hs, hf⟩ := generated_rational_group_finite_simple
  refine commutator_eq_top_of_simple ?_
  by_contra hna
  push Not at hna
  letI : CommGroup Gmat := { (inferInstance : Group Gmat) with mul_comm := hna }
  have hp := hs.prime_card
  rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder] at hp
  have h2 : 2 ∣ monsterOrder := by norm_num [monsterOrder]
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
  norm_num [monsterOrder] at this

theorem M_cgen_17 : ∀ g : Gmat, orderOf g = 17 → g ∈ commutatorSet Gmat := fun g hg =>
  have : Finite Gmat := generated_rational_group_finite_simple.2.2
  mem_commutatorSet_of_orderOf_perfect (by norm_num)
    (monsterOrder_factorization_one (by norm_num) (by norm_num [monsterOrder])
      (by norm_num [monsterOrder])) Gmat_perfect hg

theorem M_cgen_19 : ∀ g : Gmat, orderOf g = 19 → g ∈ commutatorSet Gmat := fun g hg =>
  have : Finite Gmat := generated_rational_group_finite_simple.2.2
  mem_commutatorSet_of_orderOf_perfect (by norm_num)
    (monsterOrder_factorization_one (by norm_num) (by norm_num [monsterOrder])
      (by norm_num [monsterOrder])) Gmat_perfect hg

theorem M_cgen_31 : ∀ g : Gmat, orderOf g = 31 → g ∈ commutatorSet Gmat := fun g hg =>
  have : Finite Gmat := generated_rational_group_finite_simple.2.2
  mem_commutatorSet_of_orderOf_perfect (by norm_num)
    (monsterOrder_factorization_one (by norm_num) (by norm_num [monsterOrder])
      (by norm_num [monsterOrder])) Gmat_perfect hg

theorem M_cgen_47 : ∀ g : Gmat, orderOf g = 47 → g ∈ commutatorSet Gmat := fun g hg =>
  have : Finite Gmat := generated_rational_group_finite_simple.2.2
  mem_commutatorSet_of_orderOf_perfect (by norm_num)
    (monsterOrder_factorization_one (by norm_num) (by norm_num [monsterOrder])
      (by norm_num [monsterOrder])) Gmat_perfect hg

/-- `Cgen` is perfect (corpus). -/
theorem Cgen_perfect : commutator ↥CFSG.Monster.B.Cgen = ⊤ :=
  CFSG.Monster.B.short_centralizer_generated_perfect_cover.1

/-- Elements of order 13 of `C(2A) ≅ 2.B` are commutators in `M`. -/
theorem H_Cgen_13 : ∀ g ∈ Subgroup.centralizer ({CFSG.Monster.Existence.tGmat} : Set Gmat),
    orderOf g = 13 → g ∈ commutatorSet Gmat := by
  intro g hg hord
  let e := CFSG.Monster.Tri.centEquivCgen
  have hcard : Nat.card ↥CFSG.Monster.B.Cgen = 2 * monsterBabyOrder := by
    rw [← Nat.card_congr e.toEquiv]
    exact CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveGmat.natCard_centralizer_tGmat
  haveI : Finite ↥CFSG.Monster.B.Cgen :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num [monsterBabyOrder])
  have hfac : (Nat.card ↥CFSG.Monster.B.Cgen).factorization 13 = 1 := by
    rw [hcard]
    exact CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThirteen.factorization_twoA_thirteen
  have hord' : orderOf (e ⟨g, hg⟩) = 13 := by
    rw [MulEquiv.orderOf_eq, Subgroup.orderOf_mk, hord]
  obtain ⟨a, b, hab⟩ := mem_commutatorSet_of_orderOf_perfect (by norm_num) hfac Cgen_perfect hord'
  refine ⟨((e.symm a : _) : Gmat), ((e.symm b : _) : Gmat), ?_⟩
  have : ⁅e.symm a, e.symm b⁆ = ⟨g, hg⟩ := by
    rw [← map_commutatorElement, hab]; simp
  exact congrArg Subtype.val this

end CFSG.LeanEval.Ore.M
