module

public import CFSG.LieType.Chevalley.RootCommutator

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.F4Aux

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

/-! The structure constant of an `F4` root pair with `commPairs = [(1,1)]` has absolute value
`1` or `2` (so it is a unit in every field of characteristic `≠ 2`).  This is the same argument as
`CFSG.HardMathSupport.Meierfrankenfeld.LieOdd.commConst_F4_cast_ne_zero`, reproved here to keep
the import closure small. -/

theorem repShapeCheck_F4_two : (repsOf .F4).all (repShapeCheck .F4 2) = true := by
  decide +kernel

theorem abs_factor_F4_le_two {r : ℕ × ℕ × List Factor} (hr : r ∈ repsOf .F4) :
    ∀ f ∈ r.2.2, 1 ≤ |f.2.2.2| ∧ |f.2.2.2| ≤ 2 := by
  have h := repShapeCheck_F4_two
  rw [List.all_eq_true] at h
  have h' := h r hr
  simp only [repShapeCheck, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, Nat.ble_eq] at h'
  obtain ⟨-, hC⟩ := h'
  intro f hf
  obtain ⟨h1, h2⟩ := hC f hf
  rw [Int.abs_eq_natAbs]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem hasCommFormula_rep_F4_two {r : ℕ × ℕ × List Factor} (hr : r ∈ repsOf .F4) :
    (rootOperatorFamily .F4).HasCommFormula 2 ((Tag.rootCertificate .F4).root r.1)
      ((Tag.rootCertificate .F4).root r.2.1) := by
  obtain ⟨-, -, hkeys, -, -⟩ := repShape_spec hr
  have hnd := keys_nodup_of_mem_repsOf hr
  refine ⟨factorConst r.2.2, fun p hp => ?_, commFormula_rep hr⟩
  rw [← hkeys, List.mem_map] at hp
  obtain ⟨f, hf, rfl⟩ := hp
  rw [factorConst_of_mem hnd hf]
  exact abs_factor_F4_le_two hr f hf

theorem hasCommFormula_F4_two {α β : Fin (Tag.rank .F4) → ℤ} (hα : IsRoot .F4 α)
    (hβ : IsRoot .F4 β) (hne : α ≠ β) (hne' : α ≠ -β) :
    (rootOperatorFamily .F4).HasCommFormula 2 α β := by
  obtain ⟨r, hr, w, rfl, rfl⟩ := exists_smul_rep hα hβ hne hne'
  exact (hasCommFormula_rep_F4_two hr).smul w

theorem abs_commConst_F4_le_two {α β : Fin (Tag.rank .F4) → ℤ} (hα : IsRoot .F4 α)
    (hβ : IsRoot .F4 β) (hne : α ≠ β) (hne' : α ≠ -β) (hp : commPairs .F4 α β = [(1, 1)]) :
    |commConst .F4 α β (1, 1)| ≤ 2 := by
  obtain ⟨C, hC, hF⟩ := hasCommFormula_F4_two hα hβ hne hne'
  have e1 := pinnedX_commFormula_of_commFormula hα hβ hF ℤ 1 1
  have e2 := (commConst_spec hα hβ hne hne').2 ℤ 1 1
  rw [hp] at e1 e2
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_pow,
    one_smul, Int.cast_id] at e1 e2
  have h := pinnedX_injective .F4 ℤ _ (e2.symm.trans e1)
  have hC1 := (hC (1, 1) (by rw [hp]; exact List.mem_singleton_self _)).2
  rw [h]
  simp only [pow_one, abs_mul, abs_pinnedFamilySign, one_mul]
  exact_mod_cast hC1

theorem commConst_F4_cast_ne_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    {α β : Fin (Tag.rank .F4) → ℤ} (hα : IsRoot .F4 α) (hβ : IsRoot .F4 β) (hne : α ≠ β)
    (hne' : α ≠ -β) (hp : commPairs .F4 α β = [(1, 1)]) :
    ((commConst .F4 α β (1, 1) : ℤ) : K) ≠ 0 := by
  have hb := abs_commConst_F4_le_two hα hβ hne hne' hp
  have hl := ((commConst_spec.{0} hα hβ hne hne').1 (1, 1)
    (by rw [hp]; exact List.mem_singleton_self _)).1
  have hcases : commConst .F4 α β (1, 1) = 1 ∨ commConst .F4 α β (1, 1) = -1 ∨
      commConst .F4 α β (1, 1) = 2 ∨ commConst .F4 α β (1, 1) = -2 := by
    rcases abs_cases (commConst .F4 α β (1, 1)) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  rcases hcases with h | h | h | h <;> rw [h] <;> simp [h2]

end CFSG.Applications.LeanEval.FiveTransitive.F4Aux
