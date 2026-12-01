module

public import LeanEval.Ore.Sporadic.Fi23.RepWords3
public import LeanEval.Ore.Sporadic.Fi23.BigInputs

/-!
# Fi23: S4 final, class data for `a ↦ wordJ (Wa a)` 
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi23 Asm Wit

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Conjugate elements have centralisers of the same cardinality. -/
theorem cent_card_of_isConj {G : Type*} [Group G] {x y : G} (h : IsConj x y) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card (Subgroup.centralizer ({y} : Set G)) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  subst hc
  refine Nat.card_congr (Equiv.subtypeEquiv (MulAut.conj c).toEquiv (fun z => ?_))
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, MulEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, MulAut.conj_apply]
  constructor
  · intro hz
    calc c * x * c⁻¹ * (c * z * c⁻¹) = c * (x * z) * c⁻¹ := by group
      _ = c * (z * x) * c⁻¹ := by rw [hz]
      _ = c * z * c⁻¹ * (c * x * c⁻¹) := by group
  · intro hz
    have h2 : c * (x * z) * c⁻¹ = c * (z * x) * c⁻¹ := by
      calc c * (x * z) * c⁻¹ = c * x * c⁻¹ * (c * z * c⁻¹) := by group
        _ = c * z * c⁻¹ * (c * x * c⁻¹) := hz
        _ = c * (z * x) * c⁻¹ := by group
    simpa using h2

/-- `fi23_class_data_w` from `HclsOr` and `PairAtNT` for arbitrary assembly inputs -/
theorem fi23_class_data_w_nt (A : Fin 97 → ℕ → List ℕ) (hcls : ∀ k, HclsOr A k)
    (hpair : ∀ j k : Fin 97, j < k → PairAtNT j k) (hm : ∀ k, Nprod (A k) 0 6 = atlasCent.getD (sigma k) 1) :
    (∀ a b, a ≠ b → ¬ IsConj (wordJ (Wa a)) (wordJ (Wa b))) ∧
      ∀ j : Fin 98, Nat.card (Subgroup.centralizer ({wordJ (Wa j)} : Set J)) ≤ atlasCent.getD j 1 := by
  obtain ⟨hnc, hcent⟩ := repJ_classData_nt A hcls hpair hm
  refine ⟨fun a b hab hc => hnc a b hab ?_, fun j => ?_⟩
  · exact (repWords_conj a).symm.trans (hc.trans (repWords_conj b))
  · rw [cent_card_of_isConj (repWords_conj j)]
    exact hcent j

/-- **S4.** Class data for the explicit representatives `wordJ (Wa a)` (from the wired certificates `hcls_wire`, `hpair_nt`). -/
theorem fi23_class_data_w :
    (∀ a b, a ≠ b → ¬ IsConj (wordJ (Wa a)) (wordJ (Wa b))) ∧
      ∀ j : Fin 98, Nat.card (Subgroup.centralizer ({wordJ (Wa j)} : Set J)) ≤ atlasCent.getD j 1 := by
  exact fi23_class_data_w_nt A hcls_wire hpair_nt sigma_match

end CFSG.LeanEval.Ore.Fi23S
