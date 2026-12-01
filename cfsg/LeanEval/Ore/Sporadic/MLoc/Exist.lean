module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import CFSG.Milestones.CL_LIT_Monster_existence_Griess_Conway
public import CFSG.Monster.Tri.TriangleStabMaximal
public import CFSG.LocalAnalysis.EvenSporadicStandard.Solomon78.LocMFacts
public import CFSG.HardMathSupport.Cooperstein.Coordinator.FFSporadic.B
public import CFSG.Sporadic.Bridge.MonsterModelsGriess
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMFiveTwoB

/-!
# Existence of the classes 3A, 3C, 5A in `Gmat` (`M_ex3A`, `M_ex3C`, `M_ex5A`)

From the corpus 2A-graph data of the Monster in `MGriess`: for `i ∈ {3, 4, 7}` there are 2A
involutions `α β` with `αβ` in the suborbit class `c i` of order `3, 3, 5`, `α` inverts `αβ`
and `C(α) ∩ C(αβ) = cent2 α β` has the shape `Fi23`, `Th`, (none) respectively. Transported to
`Gmat` along `griessEquivGmat`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open CFSG.Monster.Griess

private theorem card_B_eq : Nat.card CFSG.Blueprint.NativeSporadic.B = monsterBabyOrder := by
  rw [CFSG.HardMathSupport.Cooperstein.Coordinator.FFSporadic.card_B]
  norm_num [monsterBabyOrder]

/-- raw data in `MGriess` -/
theorem graph_data (i : Fin 9) :
    ∃ t α : MGriess, orderOf t = suborbitClassOrder i ∧ orderOf α = 2 ∧
      Nat.card ↥(Subgroup.centralizer ({α} : Set MGriess)) = 2 * monsterBabyOrder ∧
      α * t * α⁻¹ = t⁻¹ ∧
      TwoPointShape (Subgroup.centralizer ({α} : Set MGriess) ⊓
        Subgroup.centralizer ({t} : Set MGriess)) i := by
  obtain ⟨⟨-, -, -, -⟩, a, z, ha2, -, -, -, hA, -, hgraph⟩ :=
    CFSG.Milestones.cl_lit_monster_existence_griess_conway
  obtain ⟨-, c, -, -, -, -, hord, -, hsurj, hshape, -⟩ := hgraph
  obtain ⟨α, β, hαa, hβa, hαβ⟩ := hsurj i
  have hα2 : orderOf α = 2 := by
    rw [← ha2]; exact (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.orderOf_eq_of_isConj' hαa).symm
  have hβ2 : orderOf β = 2 := by
    rw [← ha2]; exact (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.orderOf_eq_of_isConj' hβa).symm
  have hαα : α * α = 1 := by
    have := pow_orderOf_eq_one α; rwa [hα2, sq] at this
  have hββ : β * β = 1 := by
    have := pow_orderOf_eq_one β; rwa [hβ2, sq] at this
  refine ⟨α * β, α, ?_, hα2, ?_, ?_, ?_⟩
  · rw [← hord i]
    exact CFSG.HardMathSupport.Timmesfeld.SporadicBalance.orderOf_eq_of_isConj' hαβ
  · exact CFSG.HardMathSupport.Dickson.I271.TabMFive.card_cent_of_twoA hα2 (hA α hαa) card_B_eq
  · have : α⁻¹ = α := inv_eq_of_mul_eq_one_right hαα
    have h2 : β⁻¹ = β := inv_eq_of_mul_eq_one_right hββ
    rw [mul_inv_rev, this, h2]
    calc α * (α * β) * α = (α * α) * β * α := by group
      _ = β * α := by rw [hαα, one_mul]
  · have hs := hshape α β i hαa hβa hαβ
    have heq : cent2 α β = Subgroup.centralizer ({α} : Set MGriess) ⊓
        Subgroup.centralizer ({α * β} : Set MGriess) := by
      ext x
      simp only [cent2, cent, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        calc x * (α * β) = (x * α) * β := (mul_assoc _ _ _).symm
          _ = α * (x * β) := by rw [h1, mul_assoc]
          _ = α * (β * x) := by rw [h2]
          _ = (α * β) * x := (mul_assoc _ _ _).symm
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have : α * (x * β) = α * (β * x) := by
          calc α * (x * β) = (α * x) * β := (mul_assoc _ _ _).symm
            _ = (x * α) * β := by rw [h1]
            _ = x * (α * β) := mul_assoc _ _ _
            _ = (α * β) * x := h2
            _ = α * (β * x) := mul_assoc _ _ _
        exact mul_left_cancel this
    rw [← heq]; exact hs

/-- transport of a centraliser-intersection iso along a group iso -/
theorem nonempty_inf_equiv {X X' : Type} [Group X] [Group X'] (φ : X ≃* X') (a b : X) {Q : Type}
    [Group Q] (h : Nonempty (↥(Subgroup.centralizer ({a} : Set X) ⊓
      Subgroup.centralizer ({b} : Set X)) ≃* Q)) :
    Nonempty (↥(Subgroup.centralizer ({φ a} : Set X') ⊓
      Subgroup.centralizer ({φ b} : Set X')) ≃* Q) := by
  obtain ⟨e⟩ := h
  have hm : (Subgroup.centralizer ({a} : Set X) ⊓ Subgroup.centralizer ({b} : Set X)).map
      (φ : X →* X') = Subgroup.centralizer ({φ a} : Set X') ⊓
        Subgroup.centralizer ({φ b} : Set X') := by
    rw [Subgroup.map_inf _ _ _ φ.injective,
      CFSG.EvenSporadicStandard.Solomon78.map_centralizer_equiv,
      CFSG.EvenSporadicStandard.Solomon78.map_centralizer_equiv]
  exact ⟨((MulEquiv.subgroupCongr hm).symm.trans (φ.subgroupMap _).symm).trans e⟩

@[expose] noncomputable def eG : MGriess ≃* Gmat :=
  CFSG.YGroups.Y443.griessEquivGmat CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess

theorem transfer_data {t α : MGriess} (hα : orderOf α = 2)
    (hc : Nat.card ↥(Subgroup.centralizer ({α} : Set MGriess)) = 2 * monsterBabyOrder)
    (hinv : α * t * α⁻¹ = t⁻¹) :
    orderOf (eG α) = 2 ∧
      Nat.card ↥(Subgroup.centralizer ({eG α} : Set Gmat)) = 2 * monsterBabyOrder ∧
      eG α * eG t * (eG α)⁻¹ = (eG t)⁻¹ := by
  refine ⟨by rw [MulEquiv.orderOf_eq, hα], ?_, ?_⟩
  · rw [CFSG.EvenSporadicStandard.Solomon78.card_centralizer_map, hc]
  · rw [← map_inv, ← map_mul, ← map_mul, hinv, map_inv]

theorem M_ex3A_proof : ∃ t, Is3A t := by
  obtain ⟨t, α, ht, hα, hc, hinv, hs⟩ := graph_data 3
  obtain ⟨h1, h2, h3⟩ := transfer_data (t := t) hα hc hinv
  have hs' : Nonempty (↥(Subgroup.centralizer ({α} : Set MGriess) ⊓
      Subgroup.centralizer ({t} : Set MGriess)) ≃* CFSG.Blueprint.NativeSporadic.Fi23) := hs
  have hn := nonempty_inf_equiv (Q := CFSG.Blueprint.NativeSporadic.Fi23) eG α t hs'
  have ho : orderOf (eG t) = 3 := by
    rw [MulEquiv.orderOf_eq, ht]; decide
  exact ⟨eG t, ho, eG α, h1, h2, h3, hn⟩

theorem M_ex3C_proof : ∃ t, Is3C t := by
  obtain ⟨t, α, ht, hα, hc, hinv, hs⟩ := graph_data 4
  obtain ⟨h1, h2, h3⟩ := transfer_data (t := t) hα hc hinv
  have hs' : Nonempty (↥(Subgroup.centralizer ({α} : Set MGriess) ⊓
      Subgroup.centralizer ({t} : Set MGriess)) ≃* CFSG.Blueprint.NativeSporadic.Th) := hs
  have hn := nonempty_inf_equiv (Q := CFSG.Blueprint.NativeSporadic.Th) eG α t hs'
  have ho : orderOf (eG t) = 3 := by
    rw [MulEquiv.orderOf_eq, ht]; decide
  exact ⟨eG t, ho, eG α, h1, h2, h3, hn⟩

theorem M_ex5A_proof : ∃ t, Is5A t := by
  obtain ⟨t, α, ht, hα, hc, hinv, -⟩ := graph_data 7
  obtain ⟨h1, h2, h3⟩ := transfer_data (t := t) hα hc hinv
  have ho : orderOf (eG t) = 5 := by
    rw [MulEquiv.orderOf_eq, ht]; decide
  exact ⟨eG t, ho, eG α, h1, h2, h3⟩

end CFSG.LeanEval.Ore.M
