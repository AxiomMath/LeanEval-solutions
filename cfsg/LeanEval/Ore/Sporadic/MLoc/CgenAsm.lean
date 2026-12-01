module

public import LeanEval.Ore.Sporadic.MLoc.CgenFinal
public import LeanEval.Ore.Sporadic.MLoc.BPrime
public import LeanEval.Ore.Sporadic.B
public import LeanEval.Ore.Sporadic.MHmat.HHAll
public import LeanEval.Ore.Sporadic.MLoc.Good3A

/-!
# `H_Cgen` assembled from its parts

* `hGood_of_local`: elements of `C(2A)` with a good root are commutators, from the local results
  for `C(3A)`, `C(3C)`, `C(5A)`, `C(7A)`, `C(11)` (taken as hypotheses) by conjugation.
* `H_Cgen_of_parts`: `H_Cgen` from those, plus the residual hypotheses

  * `h3B : CgL3B`, `h27 : H_Cgen_27`, `h54 : H_Cgen_54` (M-3B),
  * `hB13 … hB23` : centraliser bounds in `B` for orders 13, 17, 19, 23
    (owned by the B-D workers).

  Discharged here: `Finite B`, `ore_sporadic_B` (itself with its own sorried inputs), `M_hmat`,
  `CgL0/2/3root/7/11`.  Not imported (their modules do not build at the time of writing):
  `h5B := cgL5B_holds_C5B` (`C5B/InstanceFinal`), `hB31 := B31_bound_all`, `hB47 := B47_bound_all`
  (`B/Primes/Chain`) — plug these in when those build.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint

/-- an element of `C(2A)` with a good root and no `Hmat`-conjugate is a commutator, from the local
results for `C(3C)`, `C(5A)`, `C(7A)`, `C(11)` (by conjugation) and `Good3A` for the 3A-rooted rest -/
theorem hGood_of_local
    (h3A : Good3A)
    (h3C : ∀ g ∈ Subgroup.centralizer ({t3C} : Set Gmat), g ∈ commutatorSet Gmat)
    (h5A : ∀ g ∈ Subgroup.centralizer ({t5A} : Set Gmat), g ∈ commutatorSet Gmat)
    (h7A : ∀ g ∈ Subgroup.centralizer ({t7A} : Set Gmat), g ∈ commutatorSet Gmat)
    (h11 : ∀ g ∈ Subgroup.centralizer ({t11} : Set Gmat), g ∈ commutatorSet Gmat) :
    ∀ g ∈ Subgroup.centralizer ({tGmat} : Set Gmat), (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) →
      GoodRoot g → g ∈ commutatorSet Gmat := by
  intro g hgt hnh hgr
  by_cases hother : OtherGoodRoot g
  swap
  · rcases goodRoot_cases hgr with h | h
    · exact h3A g hgt hnh h hother
    · exact absurd h hother
  obtain ⟨t, ht, _, hr⟩ := hother
  have key : ∀ s : Gmat, IsConj s t →
      (∀ g ∈ Subgroup.centralizer ({s} : Set Gmat), g ∈ commutatorSet Gmat) →
      g ∈ commutatorSet Gmat := by
    intro s hs hloc
    obtain ⟨c, hc⟩ := isConj_iff.1 hs
    -- hc : c * s * c⁻¹ = t
    have hcomm : g * t = t * g := by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ht
      exact ((Commute.refl g).zpow_right k).eq
    refine CFSG.LeanEval.Ore.mem_commutatorSet_of_conj c⁻¹ (hloc _ ?_)
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh]
    have : c⁻¹ * g * c * s = s * (c⁻¹ * g * c) := by
      have e : s = c⁻¹ * t * c := by rw [← hc]; group
      rw [e]
      calc c⁻¹ * g * c * (c⁻¹ * t * c) = c⁻¹ * (g * t) * c := by group
        _ = c⁻¹ * (t * g) * c := by rw [hcomm]
        _ = _ := by group
    simpa [inv_inv] using this.symm
  rcases hr with h | h | h | h
  · exact key _ h h3C
  · exact key _ h h5A
  · exact key _ h h7A
  · exact key _ h h11

/-- Ore's conjecture for the Baby Monster in the native carrier -/
theorem oreB_native : ∀ b : NativeSporadic.B, b ∈ commutatorSet NativeSporadic.B := by
  haveI : IsSimpleGroup NativeSporadic.B := CFSG.Sporadic.B.fam_b_simplicity
  haveI : Finite NativeSporadic.B :=
    Nat.finite_of_card_ne_zero (by
      rw [CFSG.Monster.Existence.card_nativeB]; norm_num [CFSG.Open.monsterBabyOrder])
  have hnc : ¬ IsMulCommutative NativeSporadic.B := by
    intro hc
    letI : CommGroup NativeSporadic.B :=
      { (inferInstance : Group NativeSporadic.B) with mul_comm := hc.is_comm.comm }
    have hp := (inferInstance : IsSimpleGroup NativeSporadic.B).prime_card
    rw [CFSG.Monster.Existence.card_nativeB] at hp
    have h2 : 2 ∣ CFSG.Open.monsterBabyOrder := by norm_num [CFSG.Open.monsterBabyOrder]
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
    norm_num [CFSG.Open.monsterBabyOrder] at this
  intro b
  haveI : IsSimpleGroup (NativeSporadic.Carrier TauCeti.SporadicName.B) :=
    (inferInstance : IsSimpleGroup NativeSporadic.B)
  haveI : Finite (NativeSporadic.Carrier TauCeti.SporadicName.B) :=
    (inferInstance : Finite NativeSporadic.B)
  have := CFSG.LeanEval.Ore.ore_sporadic_B (show ¬ IsMulCommutative
    (NativeSporadic.Carrier TauCeti.SporadicName.B) from hnc)
  exact this ▸ Set.mem_univ b

/-- **H_Cgen** from the local results and the residual hypotheses
`h3B`, `h5B`, `h27`, `h54`, `hB13`, `hB17`, `hB19`, `hB23`, `hB31`, `hB47`. -/
theorem H_Cgen_of_parts
    (h3A : Good3A)
    (h3C : ∀ g ∈ Subgroup.centralizer ({t3C} : Set Gmat), g ∈ commutatorSet Gmat)
    (h5A : ∀ g ∈ Subgroup.centralizer ({t5A} : Set Gmat), g ∈ commutatorSet Gmat)
    (h7A : ∀ g ∈ Subgroup.centralizer ({t7A} : Set Gmat), g ∈ commutatorSet Gmat)
    (h11 : ∀ g ∈ Subgroup.centralizer ({t11} : Set Gmat), g ∈ commutatorSet Gmat)
    (h3B : CgL3B) (h5B : CgL5B) (h27 : H_Cgen_27) (h54 : H_Cgen_54)
    (hB13 : ∀ s : NativeSporadic.B, orderOf s = 13 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 312)
    (hB17 : ∀ s : NativeSporadic.B, orderOf s = 17 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 68)
    (hB19 : ∀ s : NativeSporadic.B, orderOf s = 19 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 38)
    (hB23 : ∀ s : NativeSporadic.B, orderOf s = 23 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 46)
    (hB31 : ∀ s : NativeSporadic.B, orderOf s = 31 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 31)
    (hB47 : ∀ s : NativeSporadic.B, orderOf s = 47 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 47) :
    ∀ g ∈ Subgroup.centralizer ({tGmat} : Set Gmat), g ∈ commutatorSet Gmat := by
  haveI : Finite NativeSporadic.B :=
    Nat.finite_of_card_ne_zero (by
      rw [CFSG.Monster.Existence.card_nativeB]; norm_num [CFSG.Open.monsterBabyOrder])
  exact H_Cgen_of oreB_native (Hmat.M_hmat)
    (hGood_of_local h3A h3C h5A h7A h11)
    (H_Cgen'_final h3B h5B h27 h54 hB13 hB17 hB19 hB23 hB31 hB47)

end CFSG.LeanEval.Ore.M
