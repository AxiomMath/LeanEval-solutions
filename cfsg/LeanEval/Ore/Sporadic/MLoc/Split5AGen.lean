module

public import LeanEval.Ore.Sporadic.MLoc.Split
public import CFSG.Sporadic.HN
public import CFSG.Blueprint.NativeSporadic

public section

namespace CFSG.LeanEval.Ore.M
open CFSG.Blueprint

theorem centralizer_commutatorSet_of_HN {G : Type} [Group G] [Finite G] {k α : G} (hk : orderOf k = 5)
    (hαk : α * k * α⁻¹ = k⁻¹)
    (hHN : commutatorSet NativeSporadic.HN = Set.univ)
    (e : ↥(Subgroup.centralizer ({α} : Set G) ⊓ Subgroup.centralizer ({k} : Set G)) ≃* NativeSporadic.HN)
    (hcard : Nat.card (Subgroup.centralizer ({k} : Set G)) ≤ 5 * 273030912000000) :
    ∀ g ∈ Subgroup.centralizer ({k} : Set G), g ∈ commutatorSet G := by
  have hcT : Nat.card NativeSporadic.HN = 273030912000000 := CFSG.Sporadic.HN.card_HN
  have hnp : ¬ (Nat.card NativeSporadic.HN).Prime := fun h => by
    rw [hcT] at h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).1
      (Dvd.intro 136515456000000 (by norm_num))
    omega
  exact @CFSG.LeanEval.Ore.MSplit.centralizer_subset_commutatorSet_of_inverted G _ _ k α 5
    Nat.prime_five (by norm_num) hk hαk NativeSporadic.HN Units.instGroup e
    CFSG.Sporadic.HN.isSimpleGroup_HN hnp hHN
    (hcard.trans (le_of_eq (congrArg (5 * ·) hcT.symm)))
end CFSG.LeanEval.Ore.M
