module

public import LeanEval.Ore.Sporadic.ThM.Inst36

/-!
# Th, Ore: classes `18a 18b 36a 36b 36c` (representatives, commutator witnesses, transfer lemmas)

The elements are the kernel-checked commutator words of `ThM/Inst36.lean`, transported to `ThG = Th` by `thEquivJ`.
`rep_<c>_spec : RepSpec i r`, `comm_<c>_G : r ∈ commutatorSet ThG`, and the non-conjugacy transfer
`ThM.Inst36` (finite search in `M = C(a)`) lives in `Th36Nc.lean`.
-/

public section

namespace CFSG.LeanEval.Ore.ThD

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 ThM

theorem rkTab_none_36 {i : Fin 48} (h : i ∈ ({26, 27, 43, 44, 45} : Finset (Fin 48))) : rkTab i = [] := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem rep_c18a_spec : RepSpec 26 r_c18a := RepSpec.of_none (rkTab_none_36 (by decide)) specG_c18a
theorem rep_c18b_spec : RepSpec 27 r_c18b := RepSpec.of_none (rkTab_none_36 (by decide)) specG_c18b
theorem rep_c36a_spec : RepSpec 43 r_c36a := RepSpec.of_none (rkTab_none_36 (by decide)) specG_c36a
theorem rep_c36b_spec : RepSpec 44 r_c36b := RepSpec.of_none (rkTab_none_36 (by decide)) specG_c36b
/-- `36c := (36b)⁻¹` (inverse pair) -/
theorem rep_c36c_spec : RepSpec 45 r_c36b⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := rep_c36b_spec
  refine ⟨?_, ?_, fun p hp => by rw [rkTab_none_36 (by decide)] at hp; simp at hp⟩
  · rw [orderOf_inv]; simpa [ord] using h1
  · rw [card_centralizer_inv]; simpa [cc] using h2

theorem rep_18a : HasRep 26 := ⟨_, rep_c18a_spec⟩
theorem rep_18b : HasRep 27 := ⟨_, rep_c18b_spec⟩
theorem rep_36a : HasRep 43 := ⟨_, rep_c36a_spec⟩
theorem rep_36b : HasRep 44 := ⟨_, rep_c36b_spec⟩
theorem rep_36c : HasRep 45 := ⟨_, rep_c36c_spec⟩

theorem comm_of_J {W : List Gen}
    (h : ∃ A B : J, A ∈ Max3.M ∧ B ∈ Max3.M ∧ A * B * A⁻¹ * B⁻¹ = wordProd W) :
    thEquivJ.symm (wordProd W) ∈ commutatorSet ThG := by
  obtain ⟨A, B, -, -, h⟩ := h
  refine ⟨thEquivJ.symm A, thEquivJ.symm B, ?_⟩
  rw [commutatorElement_def, ← h]
  simp [map_mul, map_inv]

theorem comm_c18a_G : r_c18a ∈ commutatorSet ThG := comm_of_J comm_c18a
theorem comm_c18b_G : r_c18b ∈ commutatorSet ThG := comm_of_J comm_c18b
theorem comm_c36a_G : r_c36a ∈ commutatorSet ThG := comm_of_J comm_c36a
theorem comm_c36b_G : r_c36b ∈ commutatorSet ThG := comm_of_J comm_c36b

/-- `(36b)⁻¹ = [b, a]` is a commutator too -/
theorem comm_c36c_G : r_c36b⁻¹ ∈ commutatorSet ThG := by
  obtain ⟨x, y, h⟩ := comm_c36b_G
  exact ⟨y, x, by rw [← h, commutatorElement_inv]⟩

end CFSG.LeanEval.Ore.ThD
