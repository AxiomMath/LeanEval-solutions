module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterFiniteIndex

@[expose] public section

namespace Submission.Section7SisterReductionSurjective

open Group Matrix
open Submission.BianchiPresentationGenerators
open Submission.Section7ModelRepresentation
open Submission.Section7SisterFiniteIndex

noncomputable section

abbrev coefficientMap :=
  ringOfIntegersThreeEval f4Root f4Root_spec

def fourF4 : Fin 4 → F4 :=
  ![0, 1, f4Root, 1 + f4Root]

theorem fourF4_mem_range (i : Fin 4) :
    fourF4 i ∈ coefficientMap.range := by
  fin_cases i
  · exact ⟨0, map_zero coefficientMap⟩
  · exact ⟨1, map_one coefficientMap⟩
  · exact ⟨omega, ringOfIntegersThreeEval_omega f4Root f4Root_spec⟩
  · refine ⟨1 + omega, ?_⟩
    simp [fourF4]

def fourRange (i : Fin 4) : coefficientMap.range :=
  ⟨fourF4 i, fourF4_mem_range i⟩

theorem fourRange_injective : Function.Injective fourRange := by
  intro i j hij
  have hzero_add : (0 : F4) ≠ 1 + f4Root := by
    intro h
    apply f4Root_ne_one
    have h' := congrArg (fun x : F4 ↦ x + 1) h
    simpa [add_comm, add_left_comm, add_assoc,
      CharTwo.add_self_eq_zero] using h'.symm
  have hzero_root : (0 : F4) ≠ f4Root := Ne.symm f4Root_ne_zero
  have hone_root : (1 : F4) ≠ f4Root := Ne.symm f4Root_ne_one
  have hadd_zero : (1 + f4Root : F4) ≠ 0 := Ne.symm hzero_add
  apply Fin.eq_of_val_eq
  fin_cases i <;> fin_cases j <;>
    simp [fourRange, fourF4, f4Root_ne_zero, f4Root_ne_one,
      hzero_add, hzero_root, hone_root, hadd_zero] at hij ⊢

theorem coefficientMap_surjective : Function.Surjective coefficientMap := by
  rw [← RingHom.range_eq_top]
  have hadd : coefficientMap.range.toAddSubgroup = ⊤ := by
    apply AddSubgroup.eq_top_of_le_card
    rw [card_f4]
    simpa using Nat.card_le_card_of_injective fourRange fourRange_injective
  apply SetLike.ext
  intro x
  change x ∈ coefficientMap.range.toAddSubgroup ↔ x ∈ (⊤ : AddSubgroup F4)
  rw [hadd]

theorem map_transvection
    (i j : Fin 2) (hij : i ≠ j) (a : R3) :
    reductionHom (Matrix.SpecialLinearGroup.transvection hij a) =
      Matrix.SpecialLinearGroup.transvection hij (coefficientMap a) := by
  apply Matrix.SpecialLinearGroup.ext
  intro r c
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
    simp [reductionHom, specialLinearModelHom,
      Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.SpecialLinearGroup.transvection_coe] at hij ⊢

theorem reductionHom_surjective : Function.Surjective reductionHom := by
  intro A
  apply Matrix.SL2.transvection_induction
      (fun B : SL2F4 ↦ ∃ C : SL3, reductionHom C = B)
  · intro i j hij c
    obtain ⟨a, rfl⟩ := coefficientMap_surjective c
    exact ⟨Matrix.SpecialLinearGroup.transvection hij a,
      map_transvection i j hij a⟩
  · intro B C ⟨b, hb⟩ ⟨c, hc⟩
    exact ⟨b * c, by simp [hb, hc]⟩

theorem sisterSL_index_eq_twelve : sisterSL.index = 12 := by
  rw [sisterSL, Subgroup.index_comap_of_surjective _ reductionHom_surjective,
    orderFiveSubgroup_index]

theorem sisterSubgroup_index_eq_twelve : sisterSubgroup.index = 12 := by
  rw [sisterSubgroup_index_eq_sisterSL, sisterSL_index_eq_twelve]

end

end Submission.Section7SisterReductionSurjective
