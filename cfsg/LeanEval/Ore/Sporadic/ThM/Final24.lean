module

public import LeanEval.Ore.Sporadic.ThM.Nc24
public import LeanEval.Ore.Sporadic.ThD.Basic

/-!
# Th, Ore: the classes `24a 24b 24c 24d` in `ThG`

Everything the assembly (`ThD/Conc.lean`, `Comm.lean`, `NonConj.lean`) needs, for the concrete elements
`r_r24a … r_r24d : ThG` (`thEquivJ.symm` of commutator words in `M`):
* `repSpec_24x : RepSpec i r` (order `24`, `|C| ≤ 24`; `rkTab i = []`);
* `commG_24x : r ∈ commutatorSet ThG`;
* `ncG_…`: the six non-conjugacy statements (`i = 31 … 34`).
-/

public section

namespace CFSG.LeanEval.Ore.ThM

open CFSG.LeanEval.Ore.ThD CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native
  CFSG.Blueprint.NativeSporadic

theorem repSpec_of_24 (i : Fin 48) (h : i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34) (r : ThG)
    (hr : orderOf r = 24 ∧ Nat.card (Subgroup.centralizer ({r} : Set ThG)) ≤ 24) : RepSpec i r := by
  have ho : ord i = 24 := by rcases h with rfl | rfl | rfl | rfl <;> decide
  have hc : cc i = 24 := by rcases h with rfl | rfl | rfl | rfl <;> decide
  exact RepSpec.of_none (by rcases h with rfl | rfl | rfl | rfl <;> first | rfl | decide)
    ⟨by rw [ho]; exact hr.1, by rw [hc]; exact hr.2⟩

theorem repSpec_24a : RepSpec 31 r_r24a := repSpec_of_24 31 (Or.inl rfl) _ specG_r24a
theorem repSpec_24b : RepSpec 32 r_r24b := repSpec_of_24 32 (Or.inr (Or.inl rfl)) _ specG_r24b
theorem repSpec_24c : RepSpec 33 r_r24c := repSpec_of_24 33 (Or.inr (Or.inr (Or.inl rfl))) _ specG_r24c
theorem repSpec_24d : RepSpec 34 r_r24d := repSpec_of_24 34 (Or.inr (Or.inr (Or.inr rfl))) _ specG_r24d

theorem commG_of {W : List Gen} (hc : ∃ A B : J, A ∈ Max3.M ∧ B ∈ Max3.M ∧ A * B * A⁻¹ * B⁻¹ = wordProd W) :
    thEquivJ.symm (wordProd W) ∈ commutatorSet ThG := by
  obtain ⟨A, B, -, -, h⟩ := hc
  refine ⟨thEquivJ.symm A, thEquivJ.symm B, ?_⟩
  rw [commutatorElement_def, ← h]
  simp

theorem commG_24a : r_r24a ∈ commutatorSet ThG := commG_of comm_r24a
theorem commG_24b : r_r24b ∈ commutatorSet ThG := commG_of comm_r24b
theorem commG_24c : r_r24c ∈ commutatorSet ThG := commG_of comm_r24c
theorem commG_24d : r_r24d ∈ commutatorSet ThG := commG_of comm_r24d

end CFSG.LeanEval.Ore.ThM
