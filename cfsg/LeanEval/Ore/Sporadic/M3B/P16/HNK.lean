module

public import LeanEval.Ore.Sporadic.M3B.P16.Dec
public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MLoc.FiveAUnique
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMFiveHN
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFiveCentM
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFiveCentA
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFiveCentSeven
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMFiveCo1Bridge
public import CFSG.Milestones.CL_LIT_Monster_existence_Griess_Conway
public import CFSG.Sporadic.HN.Local.Main

/-!
# `C_M(5A) ⊇ ⟨a⟩ × HN`: the HN subgroup `K = C(α) ∩ C(a)` of `Gmat`, and `|C(a)| ≤ 5 |HN|`

The standalone `CentFiveA` for `Gmat` (from `census_M_five_of_noComp`), the iso
`C(α) ∩ C(a) ≃* HN` for an explicit 2A involution `α` inverting an element `a` of order 5, and
`hdec`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B.P16

open CFSG.Blueprint CFSG.Open CFSG.Monster.Existence CFSG.Monster.Generated
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Dickson.I271
  CFSG.HardMathSupport.Dickson.I271.TabMFive

/-- transport of `C(x) ∩ C(y)` along an isomorphism -/
theorem centInfEquiv {K K' : Type*} [Group K] [Group K'] (e : K ≃* K') (x y : K) :
    Nonempty (↥(Subgroup.centralizer ({x} : Set K) ⊓ Subgroup.centralizer ({y} : Set K)) ≃*
      ↥(Subgroup.centralizer ({e x} : Set K') ⊓ Subgroup.centralizer ({e y} : Set K'))) := by
  have key : ∀ z : K, z ∈ Subgroup.centralizer ({x} : Set K) ⊓ Subgroup.centralizer ({y} : Set K) ↔
      e z ∈ Subgroup.centralizer ({e x} : Set K') ⊓ Subgroup.centralizer ({e y} : Set K') := by
    intro z
    simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, e.injective.eq_iff, e.injective.eq_iff]
  exact ⟨{ toEquiv := e.toEquiv.subtypeEquiv key
           map_mul' := fun a b => Subtype.ext (map_mul e (a : K) (b : K)) }⟩

/-- the explicit-`α` form of `invertedByTwoA_data'` for `p = 5` -/
theorem hn_iso_of_inverted {G : Type} [Group G] (hE : MonsterExistenceStatement G)
    {s α : G} (hs : orderOf s = 5) (hα2 : orderOf α = 2)
    (hαc : Nat.card ↥(Subgroup.centralizer ({α} : Set G)) = 2 * monsterBabyOrder)
    (hαs : α * s * α⁻¹ = s⁻¹) :
    Nonempty (↥(Subgroup.centralizer ({α} : Set G) ⊓ Subgroup.centralizer ({s} : Set G)) ≃*
      NativeSporadic.HN) := by
  obtain ⟨hfin, a, hcls, -, hshape⟩ := twoA_data_of_existence hE
  have hαA : IsConj a α := hcls α hα2 hαc
  have hαα : α * α = 1 := by
    have := pow_orderOf_eq_one α
    rwa [hα2, sq] at this
  have hαi : α⁻¹ = α := inv_eq_of_mul_eq_one_right hαα
  have hsodd : Odd (orderOf s⁻¹) := by rw [orderOf_inv, hs]; decide
  have hinv' : α * s⁻¹ * α⁻¹ = (s⁻¹)⁻¹ := by
    have := conj_inv (a := s) (b := α)
    rw [hαs, inv_inv] at this
    rw [inv_inv]
    exact this.symm
  have hβ : IsConj a (s⁻¹ * α) := hαA.trans (isConj_mul_of_inverts_odd hinv' hsodd)
  have hαβ : α * (s⁻¹ * α) = s := by
    calc α * (s⁻¹ * α) = α * s⁻¹ * α⁻¹ := by rw [hαi]; group
      _ = s := by rw [hinv', inv_inv]
  obtain ⟨i, hi, hsh⟩ := hshape α (s⁻¹ * α) hαA hβ
  rw [hαβ, hs] at hi
  have hsh' : TwoPointShape
      (Subgroup.centralizer ({α} : Set G) ⊓ Subgroup.centralizer ({s} : Set G)) i := by
    have := centralizer_inf_centralizer_mul_eq α (s⁻¹ * α)
    rw [hαβ] at this
    rw [← this]
    exact hsh
  fin_cases i <;> first | exact hsh' | (exfalso; simp [suborbitClassOrder] at hi)

/-- `CentFiveA` for `Gmat` (the bound proved inside `census_M_five_of_noComp`) -/
theorem centFiveA_Gmat : CentFiveA Gmat := by
  have hA : CentFiveA MGriess := TabMFive.centFiveA_MGriess_res
    ⟨TabBFiveCent.tabBFiveACard_holds, TabMFive.not_seven_dvd_card_centralizer_zFive⟩
    TabMFive.co1FiveInputs
  exact CentFiveA.of_equiv (CFSG.LeanEval.Ore.M.eG.symm) hA

/-- for `a ∈ Gmat` of order 5 inverted by a 2A involution `α`: `K = C(α) ∩ C(a) ≃* HN` -/
theorem hn_iso_Gmat {α a : Gmat} (ha : orderOf a = 5) (hα2 : orderOf α = 2)
    (hαc : Nat.card ↥(Subgroup.centralizer ({α} : Set Gmat)) = 2 * monsterBabyOrder)
    (hαa : α * a * α⁻¹ = a⁻¹) :
    Nonempty (↥(Subgroup.centralizer ({α} : Set Gmat) ⊓ Subgroup.centralizer ({a} : Set Gmat)) ≃*
      NativeSporadic.HN) := by
  obtain ⟨e1, e2, e3⟩ := CFSG.LeanEval.Ore.M.Uniq.transport_inv hα2 hαc hαa
  have hE : MonsterExistenceStatement MGriess :=
    CFSG.Milestones.cl_lit_monster_existence_griess_conway
  have hα2' : orderOf (CFSG.LeanEval.Ore.M.eG.symm α) = 2 := e1
  have ha' : orderOf (CFSG.LeanEval.Ore.M.eG.symm a) = 5 := by
    rw [MulEquiv.orderOf_eq, ha]
  have hc' : Nat.card ↥(Subgroup.centralizer ({CFSG.LeanEval.Ore.M.eG.symm α} : Set MGriess)) =
      2 * monsterBabyOrder := by
    rw [CFSG.HardMathSupport.Timmesfeld.SporadicBalance.card_centralizer_mulEquiv_apply
      (CFSG.LeanEval.Ore.M.eG.symm) α]
    exact hαc
  obtain ⟨f⟩ := hn_iso_of_inverted hE ha' hα2' hc' e3
  obtain ⟨g⟩ := centInfEquiv CFSG.LeanEval.Ore.M.eG (CFSG.LeanEval.Ore.M.eG.symm α)
    (CFSG.LeanEval.Ore.M.eG.symm a)
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at g
  exact ⟨f.symm.trans g |>.symm⟩

end CFSG.LeanEval.Ore.M3B.P16
