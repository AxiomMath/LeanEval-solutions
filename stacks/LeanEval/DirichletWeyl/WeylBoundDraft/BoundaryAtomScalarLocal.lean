module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomData
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryScalarProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.InducingPairData
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterModFour

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryAtomScalarLocal
open Complex BoundaryScalarProjection BoundaryPartialFourierDecomposition BoundaryFourTensorRows

lemma axis_character {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) :
    HasCharacter κ (fun cd=>axis κ cd.1 cd.2) := by
  intro u c d
  have hc : (u:ZMod q)*c=0 ↔ c=0 := by
    simpa only [mul_zero] using (u.mul_right_inj (b:=c) (c:=0))
  simp only [axis,hc,map_mul]
  by_cases h : c=0 <;> simp only [h,ite_true,ite_false,mul_zero]

lemma transverse_character {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) :
    HasCharacter κ⁻¹ (fun cd=>transverse κ cd.1 cd.2) := by
  intro u c d
  have hc : (u:ZMod q)*c=0 ↔ c=0 := by
    simpa only [mul_zero] using (u.mul_right_inj (b:=c) (c:=0))
  simp only [transverse,hc,map_mul]
  by_cases h : c=0 <;> simp only [h,ite_true,ite_false,mul_zero]

lemma four_zero_character : HasCharacter (1 : DirichletCharacter ℂ 4) (fun cd=>zeroRow cd.1 cd.2) := by
  intro u c d
  rw [MulChar.one_apply_coe,one_mul]
  rcases CharacterModFour.units_eq u with rfl|rfl <;>
    simp [zeroRow]

lemma four_unit_character : HasCharacter (1 : DirichletCharacter ℂ 4) (fun cd=>unitRow cd.1 cd.2) := by
  intro u c d
  rw [MulChar.one_apply_coe,one_mul]
  rcases CharacterModFour.units_eq u with rfl|rfl <;>
    simp [unitRow]

lemma four_middle_character : HasCharacter (1 : DirichletCharacter ℂ 4) (fun cd=>middleRow cd.1 cd.2) := by
  intro u c d
  have hn : -(2:ZMod 4)=2 := by decide +kernel
  rw [MulChar.one_apply_coe,one_mul]
  rcases CharacterModFour.units_eq u with rfl|rfl
  · simp [middleRow]
  · have hc : -c=2 ↔ c=2 := by rw [neg_eq_iff_eq_neg,hn]
    simp [middleRow,hc]

lemma four_admissible (χ : DirichletCharacter ℂ 4) : InducingPairData.Admissible χ 1 := by
  apply InducingPairData.of_alternatives χ 1
  left
  rw [inv_pow,CharacterModFour.square_eq_one,inv_one]

lemma one_character : HasCharacter (1 : DirichletCharacter ℂ 1) (fun _=>1) := by
  intro u c d
  simp only [MulChar.one_apply_coe,mul_one]

lemma one_admissible (χ : DirichletCharacter ℂ 1) : InducingPairData.Admissible χ 1 := by
  apply InducingPairData.of_alternatives χ 1
  left
  apply MulChar.ext
  intro u
  have hu : (u:ZMod 1)=1 := Subsingleton.elim _ _
  simp only [hu,map_one]

end DirichletWeylBound.BoundaryAtomScalarLocal
