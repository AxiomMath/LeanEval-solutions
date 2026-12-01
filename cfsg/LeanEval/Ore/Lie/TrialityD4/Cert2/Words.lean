module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Words0
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Words1
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Words2
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Words3
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Words4
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Words5
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Words6
public import LeanEval.Ore.Lie.TrialityD4.Cert2.Words7

@[expose] public section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

theorem permOf_eq_word (k : Fin 8) : ∃ w : List ℤ, (∀ l ∈ w, l = 1 ∨ l = 2 ∨ l = -1 ∨ l = -2) ∧
    permOf k = wordPerm w := by
  fin_cases k
  all_goals first
    | exact ⟨_, by decide, permOf_0_eq⟩
    | exact ⟨_, by decide, permOf_1_eq⟩
    | exact ⟨_, by decide, permOf_2_eq⟩
    | exact ⟨_, by decide, permOf_3_eq⟩
    | exact ⟨_, by decide, permOf_4_eq⟩
    | exact ⟨_, by decide, permOf_5_eq⟩
    | exact ⟨_, by decide, permOf_6_eq⟩
    | exact ⟨_, by decide, permOf_7_eq⟩

theorem letterPerm_mem (l : ℤ) (hl : l = 1 ∨ l = 2 ∨ l = -1 ∨ l = -2) :
    letterPerm l ∈ Subgroup.closure {permA, permB} := by
  have hA : permA ∈ Subgroup.closure {permA, permB} := Subgroup.subset_closure (by simp)
  have hB : permB ∈ Subgroup.closure {permA, permB} := Subgroup.subset_closure (by simp)
  unfold letterPerm
  split_ifs
  · exact hA
  · exact hB
  · exact inv_mem hA
  · exact inv_mem hB

theorem wordPerm_mem (w : List ℤ) (hw : ∀ l ∈ w, l = 1 ∨ l = 2 ∨ l = -1 ∨ l = -2) :
    wordPerm w ∈ Subgroup.closure {permA, permB} := by
  unfold wordPerm
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  exact letterPerm_mem l (hw l (List.mem_reverse.1 hl))

theorem closure_permOf_eq :
    Subgroup.closure (Set.range permOf) = Subgroup.closure {permA, permB} := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨w, hw, e⟩ := permOf_eq_word k
    rw [e]; exact wordPerm_mem w hw
  · rw [Subgroup.closure_le]
    have h2 : permOf 2 ∈ Subgroup.closure (Set.range permOf) := Subgroup.subset_closure ⟨2, rfl⟩
    have h3 : permOf 3 ∈ Subgroup.closure (Set.range permOf) := Subgroup.subset_closure ⟨3, rfl⟩
    have h0 : permOf 0 ∈ Subgroup.closure (Set.range permOf) := Subgroup.subset_closure ⟨0, rfl⟩
    have h1 : permOf 1 ∈ Subgroup.closure (Set.range permOf) := Subgroup.subset_closure ⟨1, rfl⟩
    have h4 : permOf 4 ∈ Subgroup.closure (Set.range permOf) := Subgroup.subset_closure ⟨4, rfl⟩
    intro x hx
    rcases hx with rfl | rfl
    · exact mul_mem h3 h2
    · exact mul_mem (mul_mem (mul_mem h0 h4) h1) h3

theorem permOf_zero_ne_one : permOf 0 ≠ 1 := by
  intro h
  have := congrArg (fun p : Equiv.Perm (Fin 819) => (p 1 : ℕ)) h
  simp only [permOf_val, Equiv.Perm.coe_one, id_eq] at this
  revert this
  decide +kernel

end CFSG.LeanEval.Ore.TrialityD4Cert2
