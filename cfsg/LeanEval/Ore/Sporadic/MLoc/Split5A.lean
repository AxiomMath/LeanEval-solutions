module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MLoc.Split5AGen
public import CFSG.HardMathSupport.Dickson.BMRows.CensusM5
public import CFSG.Sporadic.HN

/-!
# H-split for 5A: `C(t5A) = 5 × HN`

For `k` of order 5 inverted by a 2A-involution `α` of `MGriess`: `K = C(α) ∩ C(k) ≅ HN` (corpus
`invertedByTwoA_data'`) and `|C(k)| ≤ 5 |HN|` (`CentFiveA`); `MSplit.centralizer_subset_commutatorSet_of_inverted`
finishes, given Ore for `HN`. Transported to `Gmat` along `griessEquivGmat`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Open CFSG.Blueprint CFSG.Monster.Existence CFSG.Monster.Griess CFSG.Monster.Generated
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Dickson.I271

theorem local5A_Griess (hHN : commutatorSet NativeSporadic.HN = Set.univ)
    {k : MGriess} (hk : orderOf k = 5) (hinv : InvertedByTwoA k) :
    ∀ g ∈ Subgroup.centralizer ({k} : Set MGriess), g ∈ commutatorSet MGriess := by
  have hE : MonsterExistenceStatement MGriess :=
    CFSG.Milestones.cl_lit_monster_existence_griess_conway
  have hA : CentFiveA MGriess := TabMFive.centFiveA_MGriess_res
    ⟨TabBFiveCent.tabBFiveACard_holds, TabMFive.not_seven_dvd_card_centralizer_zFive⟩
    TabMFive.co1FiveInputs
  obtain ⟨hfin, α, hα2, hαc, hαk, i, hi, hsh⟩ :=
    TabMFive.invertedByTwoA_data' hE Nat.prime_five (by norm_num) hk hinv
  haveI : Finite MGriess := hfin
  have hHN' : Nonempty (↥(Subgroup.centralizer ({α} : Set MGriess) ⊓
      Subgroup.centralizer ({k} : Set MGriess)) ≃* NativeSporadic.HN) := by
    fin_cases i <;> first | exact hsh | (exfalso; simp [suborbitClassOrder] at hi)
  obtain ⟨e⟩ := hHN'
  exact centralizer_commutatorSet_of_HN hk hαk hHN e
    (hA k hk hinv)

/-- Every element of `C(t)` is a commutator, for every `t` of class 5A, given Ore for `HN`. -/
theorem local_of_Is5A (hHN : commutatorSet NativeSporadic.HN = Set.univ) {t : Gmat}
    (ht : Is5A t) : ∀ g ∈ Subgroup.centralizer ({t} : Set Gmat), g ∈ commutatorSet Gmat := by
  obtain ⟨ht5, hinv⟩ := ht
  let φ := CFSG.YGroups.Y443.griessEquivGmat CFSG.YGroups.Y443.Gmat_eq_AutO_of_stroth
  have hk : orderOf (φ.symm t) = 5 := by rw [MulEquiv.orderOf_eq]; exact ht5
  have hinv' : InvertedByTwoA (φ.symm t) := hinv.map φ.symm
  intro g hg
  have hg' : φ.symm g ∈ Subgroup.centralizer ({φ.symm t} : Set MGriess) := by
    rw [Subgroup.mem_centralizer_singleton_iff] at hg ⊢
    rw [← map_mul, ← map_mul, hg]
  obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 (local5A_Griess hHN hk hinv' _ hg')
  refine mem_commutatorSet_iff.2 ⟨φ a, φ b, ?_⟩
  rw [← map_commutatorElement, hab]; simp

end CFSG.LeanEval.Ore.M
