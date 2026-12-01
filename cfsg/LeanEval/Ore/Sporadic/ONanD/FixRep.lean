module

public import LeanEval.Ore.Sporadic.ONanD.RepWord
public import LeanEval.Ore.Sporadic.ONanD.FixThms0
public import LeanEval.Ore.Sporadic.ONanD.FixThms1
public import LeanEval.Ore.Sporadic.ONanD.FixThms2
public import LeanEval.Ore.Sporadic.ONanD.FixThms3
public import LeanEval.Ore.Sporadic.ONanD.FixThms4
public import LeanEval.Ore.Sporadic.ONanD.FixThms5

/-!
# O'Nan: `fix_rep_eq` from the FixKit line counts
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.ONanD

open CFSG.Sporadic.ON CFSG.Sporadic.ON.Native FixKit.ONJ

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem fix_rep_two_mul (i : Fin 30) :
    2 * Nat.card {j : Fin nLines // rep i • j = j} = 2 * fixTab i := by
  fin_cases i
  · have h := fixl_0
    have e : rep ⟨0, by omega⟩ = ([2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_1
    have e : rep ⟨1, by omega⟩ = ([0, 2, 2, 2, 0, 2, 0, 3, 0, 2, 0, 3, 0, 2, 1, 3, 1, 3, 3, 3, 1, 3, 1, 2, 1, 3, 1, 2].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_2
    have e : rep ⟨2, by omega⟩ = ([3, 0, 3, 0, 2, 0, 2, 2, 2, 2, 2, 3, 3, 0, 2, 2, 3, 3, 3, 3, 3, 1, 3, 1, 2, 1, 2, 3, 3, 1, 2, 2].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_3
    have e : rep ⟨3, by omega⟩ = ([2, 2, 2, 2, 0, 3, 0, 3, 3, 3, 0, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 2].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_4
    have e : rep ⟨4, by omega⟩ = ([2, 0, 2, 0, 2, 0, 2, 0, 3, 3, 0, 2, 2, 0, 2, 0, 3, 1, 3, 1, 3, 1, 3, 1, 3, 3, 1, 2, 2, 1, 3, 1].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_5
    have e : rep ⟨5, by omega⟩ = ([2, 0, 3, 0, 3, 0, 2, 2, 0, 2, 2, 0, 3, 0, 2, 2, 3, 1, 3, 3, 1, 2, 1, 2, 1, 3, 3, 3, 1, 2, 1, 3].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_6
    have e : rep ⟨6, by omega⟩ = ([2, 2, 2, 2, 2, 0, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 3, 3, 3, 3, 3, 1, 2, 2].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_7
    have e : rep ⟨7, by omega⟩ = ([0, 3, 0, 3, 3, 0, 2, 0, 3, 0, 2, 2, 0, 2, 0, 1, 3, 1, 2, 2, 1, 2, 1, 1, 3, 1, 3, 3, 1, 2].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_8
    have e : rep ⟨8, by omega⟩ = ([3, 0, 3, 3, 0, 2, 2, 0, 2, 2, 2, 0, 3, 3, 3, 0, 2, 0, 2, 3, 3, 3, 1, 3, 3, 1, 2, 2, 1, 2, 3, 1, 3, 1, 2, 2, 2, 1].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_9
    have e : rep ⟨9, by omega⟩ = ([2, 0, 2, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 2, 1, 3, 3, 3, 3, 3, 1, 3, 3, 3, 1, 3, 3, 1, 3, 1, 3, 3].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_10
    have e : rep ⟨10, by omega⟩ = ([2, 2, 0, 2, 2, 0, 2, 0, 3, 3, 0, 2, 2, 2, 0, 2, 3, 3, 1, 3, 3, 3, 1, 3, 3, 3, 1, 2, 2, 1, 3, 1].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_11
    have e : rep ⟨11, by omega⟩ = ([0, 3, 3, 3, 3, 3, 0, 3, 3, 2, 2, 2, 1, 2, 2, 1, 2, 2].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_12
    have e : rep ⟨12, by omega⟩ = ([0, 2, 2, 2, 2, 2, 0, 3, 0, 2, 2, 2, 2, 0, 3, 3, 3, 1, 2, 1, 3, 3, 3, 3, 3, 1, 2, 2, 1, 3, 3, 3].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_13
    have e : rep ⟨13, by omega⟩ = ([3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_14
    have e : rep ⟨14, by omega⟩ = ([3, 0, 2, 0, 3, 3, 3, 0, 3, 1, 3, 1, 2, 2, 1, 2, 2, 2].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_15
    have e : rep ⟨15, by omega⟩ = ([2, 2, 0, 2, 2, 0, 2, 0, 3, 2, 0, 2, 2, 2, 0, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 1, 3, 3, 3, 1, 3].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_16
    have e : rep ⟨16, by omega⟩ = ([3, 3, 3, 0, 2, 2, 2, 0, 3, 3, 0, 2, 2, 2, 0, 3, 0, 2, 0, 2, 2, 1, 3, 3, 3, 1, 2, 2, 2, 3, 1, 3, 1, 2, 1, 3, 3, 3, 1, 2].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_17
    have e : rep ⟨17, by omega⟩ = ([3, 0, 3, 3, 0, 2, 2, 2, 2, 2, 2, 0, 3, 0, 3, 3, 3, 3, 3, 3, 1, 2, 2, 1, 2, 1, 2, 1].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_18
    have e : rep ⟨18, by omega⟩ = ([2, 2, 2, 2, 2, 0, 3, 0, 3, 0, 2, 2, 0, 3, 0, 2, 2, 0, 1, 2, 1, 2, 1, 3, 3, 3, 3, 3, 1, 3, 3, 1, 2, 1, 3, 3].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_19
    have e : rep ⟨19, by omega⟩ = ([0, 2, 0, 2, 2, 0, 3, 0, 2, 2, 0, 2, 0, 2, 2, 2, 0, 3, 3, 1, 2, 1, 3, 3, 1, 3, 1, 1, 3, 3, 3, 1, 3, 1].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_20
    have e : rep ⟨20, by omega⟩ = ([3, 3, 0, 3, 3, 3, 0, 0, 2, 0, 2, 2, 0, 3, 3, 0, 2, 1, 2, 2, 2, 1, 2, 2, 3, 1, 2, 2, 1, 3, 3, 1, 3, 1].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_21
    have e : rep ⟨21, by omega⟩ = ([2, 0, 3, 0, 2, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 3, 3, 1, 3, 3, 3, 3, 3, 1, 2, 1, 3, 3, 3, 3, 1, 3, 3].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_22
    have e : rep ⟨22, by omega⟩ = ([0, 2, 2, 0, 3, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 3, 3, 1, 3, 3].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_23
    have e : rep ⟨23, by omega⟩ = ([0, 2, 0, 2, 2, 2, 2, 2, 2, 0, 0, 3, 3, 3, 3, 0, 3, 1, 3, 3, 3, 3, 3, 3, 1, 3, 1, 2, 1, 2, 2, 2, 2, 1].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_24
    have e : rep ⟨24, by omega⟩ = ([2, 2, 2, 0, 3, 3, 0, 3, 0, 3, 0, 2, 2, 2, 1, 3, 3, 3, 3, 3, 1, 2, 1, 2, 1, 2].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_25
    have e : rep ⟨25, by omega⟩ = ([2, 2, 0, 3, 0, 2, 0, 3, 3, 3, 1, 2, 1, 3, 3, 2, 2, 2, 1, 3].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_26
    have e : rep ⟨26, by omega⟩ = ([3, 3, 0, 2, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2, 2, 0, 3, 3, 3, 1, 3, 1, 2, 2, 1, 3, 3, 1, 3, 3, 3, 3, 3, 1, 3].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_27
    have e : rep ⟨27, by omega⟩ = ([0, 2, 2, 2, 0, 2, 2, 0, 3, 0, 2, 0, 2, 0, 3, 3, 3, 3, 1, 3, 3, 3, 1, 2, 2, 1, 3, 1, 3, 1, 2, 1].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_28
    have e : rep ⟨28, by omega⟩ = ([0, 2, 2, 0, 2, 2, 0, 2, 2, 0, 3, 0, 3, 0, 3, 1, 3, 3, 1, 1, 2, 1, 2, 1, 3, 3, 1, 3].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]
  · have h := fixl_29
    have e : rep ⟨29, by omega⟩ = ([2, 2, 0, 2, 2, 0, 0, 2, 0, 3, 0, 3, 0, 2, 2, 1, 3, 3, 1, 3, 3, 3, 3, 1, 2, 1, 2, 1, 3, 1].map letterJ).prod := by
      rw [rep_eq_word]; rfl
    rw [e]; rw [h]; simp [fixTab]

theorem fix_rep_eq (i : Fin 30) : Nat.card {x : Fin 122760 // rep i • x = x} = fixTab i := by
  show Nat.card {x : Fin nLines // rep i • x = x} = fixTab i
  have := fix_rep_two_mul i
  omega

end CFSG.LeanEval.Ore.ONanD
