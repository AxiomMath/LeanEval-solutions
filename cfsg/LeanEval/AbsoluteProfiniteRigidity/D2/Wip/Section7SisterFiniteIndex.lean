module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7ModelRepresentation
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic

@[expose] public section

namespace Submission.Section7SisterFiniteIndex

open Group Matrix
open Submission.BianchiPresentationGenerators
open Submission.Section7ModelRepresentation

noncomputable section

local instance primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev F4 := GaloisField 2 2
abbrev SL2F4 := Matrix.SpecialLinearGroup (Fin 2) F4
abbrev GL2F4 := Matrix.GeneralLinearGroup (Fin 2) F4

theorem card_f4 : Nat.card F4 = 4 := by
  simpa using GaloisField.card 2 2 (by decide)

theorem card_f4_units : Nat.card F4ˣ = 3 := by
  rw [Nat.card_units, card_f4]

noncomputable def f4Generator : F4ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := F4ˣ))

theorem f4Generator_generates (x : F4ˣ) :
    x ∈ Subgroup.zpowers f4Generator :=
  Classical.choose_spec (IsCyclic.exists_generator (α := F4ˣ)) x

theorem f4Generator_order : orderOf f4Generator = 3 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers f4Generator_generates,
    card_f4_units]

noncomputable def f4Root : F4 := f4Generator

theorem f4Root_ne_zero : f4Root ≠ 0 := Units.ne_zero f4Generator

theorem f4Root_ne_one : f4Root ≠ 1 := by
  intro h
  have hg : f4Generator = 1 := Units.ext h
  have : orderOf f4Generator = 1 := orderOf_eq_one_iff.mpr hg
  rw [f4Generator_order] at this
  omega

theorem f4Root_cube : f4Root ^ 3 = 1 := by
  have h : f4Generator ^ 3 = 1 := by
    rw [← f4Generator_order]
    exact pow_orderOf_eq_one f4Generator
  exact congrArg Units.val h

theorem f4Root_spec : f4Root ^ 2 - f4Root + 1 = 0 := by
  have hfactor :
      (f4Root - 1) * (f4Root ^ 2 + f4Root + 1) = 0 := by
    calc
      (f4Root - 1) * (f4Root ^ 2 + f4Root + 1) =
          f4Root ^ 3 - 1 := by ring
      _ = 0 := by rw [f4Root_cube, sub_self]
  have hquad : f4Root ^ 2 + f4Root + 1 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr f4Root_ne_one)
  simpa only [CharTwo.sub_eq_add] using hquad

theorem f4Root_sq : f4Root ^ 2 = f4Root - 1 := by
  linear_combination f4Root_spec

theorem f4Root_quad_add : f4Root ^ 2 + f4Root + 1 = 0 := by
  simpa only [CharTwo.sub_eq_add] using f4Root_spec

theorem f4Root_add_sq : f4Root + f4Root ^ 2 = 1 := by
  apply CharTwo.add_eq_zero.mp
  simpa [add_comm, add_left_comm, add_assoc] using f4Root_quad_add

theorem f4Root_pow_four : f4Root ^ 4 = f4Root := by
  calc
    f4Root ^ 4 = f4Root ^ 3 * f4Root := by ring
    _ = f4Root := by rw [f4Root_cube, one_mul]

theorem f4Root_pow_five : f4Root ^ 5 = f4Root ^ 2 := by
  calc
    f4Root ^ 5 = f4Root ^ 3 * f4Root ^ 2 := by ring
    _ = f4Root ^ 2 := by rw [f4Root_cube, one_mul]

noncomputable def orderFiveMatrix : Matrix (Fin 2) (Fin 2) F4 :=
  !![0, 1; 1, f4Root]

theorem orderFiveMatrix_det : orderFiveMatrix.det = 1 := by
  rw [Matrix.det_fin_two]
  simp [orderFiveMatrix, CharTwo.neg_eq]

noncomputable def orderFiveSL : SL2F4 :=
  ⟨orderFiveMatrix, orderFiveMatrix_det⟩

theorem orderFiveMatrix_pow_five : orderFiveMatrix ^ 5 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orderFiveMatrix, pow_succ, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    ring_nf <;>
    simp only [f4Root_cube, f4Root_pow_four, f4Root_pow_five,
      CharTwo.ofNat_eq_mod]
  all_goals try {
    simpa [add_comm, add_left_comm, add_assoc] using f4Root_quad_add }
  all_goals simpa using f4Root_add_sq

theorem orderFiveSL_pow_five : orderFiveSL ^ 5 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  exact congrFun (congrFun orderFiveMatrix_pow_five i) j

theorem orderFiveSL_ne_one : orderFiveSL ≠ 1 := by
  intro h
  have hentry := congrFun (congrFun (congrArg Subtype.val h) 0) 1
  simpa [orderFiveSL, orderFiveMatrix] using hentry

theorem orderFiveSL_order : orderOf orderFiveSL = 5 := by
  have hdvd : orderOf orderFiveSL ∣ 5 :=
    orderOf_dvd_of_pow_eq_one orderFiveSL_pow_five
  rcases Nat.prime_five.eq_one_or_self_of_dvd _ hdvd with h | h
  · exact (orderFiveSL_ne_one (orderOf_eq_one_iff.mp h)).elim
  · exact h

theorem card_orderFiveSubgroup :
    Nat.card (Subgroup.zpowers orderFiveSL) = 5 := by
  rw [Nat.card_zpowers, orderFiveSL_order]

noncomputable def slEquivDetKer :
    SL2F4 ≃* (Matrix.GeneralLinearGroup.det : GL2F4 →* F4ˣ).ker where
  toFun g := ⟨Matrix.SpecialLinearGroup.toGL g, by simp⟩
  invFun g := ⟨(g.1 : Matrix (Fin 2) (Fin 2) F4), by
    exact congrArg Units.val g.2⟩
  left_inv _ := rfl
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    rfl
  map_mul' _ _ := by
    apply Subtype.ext
    apply Units.ext
    rfl

theorem card_gl2f4 : Nat.card GL2F4 = 180 := by
  letI : Fintype F4 := Fintype.ofFinite F4
  have hc : Fintype.card F4 = 4 := by
    rw [Fintype.card_eq_nat_card, card_f4]
  rw [Matrix.card_GL_field]
  simp [hc, Fin.prod_univ_succ]

theorem detKer_index :
    (Matrix.GeneralLinearGroup.det : GL2F4 →* F4ˣ).ker.index = 3 := by
  rw [Subgroup.index_ker]
  have hrange :
      (Matrix.GeneralLinearGroup.det : GL2F4 →* F4ˣ).range = ⊤ :=
    MonoidHom.range_eq_top.mpr Matrix.GeneralLinearGroup.det_surjective
  rw [hrange, Subgroup.card_top, card_f4_units]

theorem card_sl2f4 : Nat.card SL2F4 = 60 := by
  have hcardKer :
      Nat.card (Matrix.GeneralLinearGroup.det : GL2F4 →* F4ˣ).ker = 60 := by
    have hmul :=
      (Matrix.GeneralLinearGroup.det : GL2F4 →* F4ˣ).ker.card_mul_index
    rw [detKer_index, card_gl2f4] at hmul
    omega
  rw [Nat.card_congr slEquivDetKer.toEquiv, hcardKer]

theorem orderFiveSubgroup_index :
    (Subgroup.zpowers orderFiveSL).index = 12 := by
  have hmul := (Subgroup.zpowers orderFiveSL).index_mul_card
  rw [card_orderFiveSubgroup, card_sl2f4] at hmul
  omega

theorem center_sl2f4_eq_bot :
    Subgroup.center SL2F4 = ⊥ := by
  apply le_antisymm
  · intro A hA
    rw [Matrix.SpecialLinearGroup.mem_center_iff] at hA
    obtain ⟨r, hr, hrA⟩ := hA
    have hr1 : r = 1 := by
      norm_num at hr
      rcases hr with h | h
      · exact h
      · simpa only [CharTwo.neg_eq] using h
    rw [Subgroup.mem_bot]
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    simpa [hr1] using (congrFun (congrFun hrA i) j).symm
  · exact bot_le

noncomputable def reductionHom : SL3 →* SL2F4 :=
  specialLinearModelHom f4Root f4Root_spec

noncomputable def sisterSL : Subgroup SL3 :=
  (Subgroup.zpowers orderFiveSL).comap reductionHom

theorem sisterSL_index_le_twelve : sisterSL.index ≤ 12 := by
  rw [sisterSL, Subgroup.index_comap]
  calc
    (Subgroup.zpowers orderFiveSL).relIndex reductionHom.range ≤
        (Subgroup.zpowers orderFiveSL).relIndex ⊤ :=
      Subgroup.relIndex_le_of_le_right le_top (by
        rw [Subgroup.relIndex_top_right, orderFiveSubgroup_index]
        decide)
    _ = (Subgroup.zpowers orderFiveSL).index :=
      Subgroup.relIndex_top_right _
    _ = 12 := orderFiveSubgroup_index

theorem center_sl3_le_sisterSL :
    Subgroup.center SL3 ≤ sisterSL := by
  intro A hA
  change reductionHom A ∈ Subgroup.zpowers orderFiveSL
  have hcenter : reductionHom A ∈ Subgroup.center SL2F4 :=
    specialLinearModelHom_maps_center f4Root f4Root_spec hA
  rw [center_sl2f4_eq_bot, Subgroup.mem_bot] at hcenter
  rw [hcenter]
  exact Subgroup.one_mem _

noncomputable def sisterSubgroup : Subgroup PSL3 :=
  Subgroup.map project sisterSL

theorem sisterSubgroup_index_eq_sisterSL :
    sisterSubgroup.index = sisterSL.index := by
  exact Subgroup.index_map_eq sisterSL
    (QuotientGroup.mk'_surjective (Subgroup.center SL3))
    (by
      rw [show project.ker = Subgroup.center SL3 by
        change (QuotientGroup.mk' (Subgroup.center SL3)).ker =
          Subgroup.center SL3
        exact QuotientGroup.ker_mk'
          (G := SL3) (N := Subgroup.center SL3)]
      exact center_sl3_le_sisterSL)

theorem sisterSubgroup_index_le_twelve :
    sisterSubgroup.index ≤ 12 := by
  rw [sisterSubgroup_index_eq_sisterSL]
  exact sisterSL_index_le_twelve

theorem sisterSubgroup_index_ne_zero :
    sisterSubgroup.index ≠ 0 := by
  rw [sisterSubgroup_index_eq_sisterSL]
  have htarget :
      (Subgroup.zpowers orderFiveSL).relIndex (⊤ : Subgroup SL2F4) ≠ 0 := by
    rw [Subgroup.relIndex_top_right, orderFiveSubgroup_index]
    decide
  have hcomap := Subgroup.relIndex_comap_ne_zero reductionHom htarget
  simpa [sisterSL, Subgroup.relIndex_top_right] using hcomap

noncomputable instance sisterSubgroup_finiteIndex :
    sisterSubgroup.FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr sisterSubgroup_index_ne_zero

end

end Submission.Section7SisterFiniteIndex
