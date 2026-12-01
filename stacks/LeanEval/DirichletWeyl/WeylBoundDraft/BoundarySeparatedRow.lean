module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomTensor

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundarySeparatedRow
open Complex CharacterCRT BoundaryPartialFourierDecomposition

/-- Separated CRT normal form, allowing either factor to be modulus one. -/
def row {a b : ℕ} (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) (c d : ZMod (a*b)) : ℂ :=
  axis κ (ZMod.chineseRemainder h c).1 (ZMod.chineseRemainder h d).1 *
    η⁻¹ (ZMod.chineseRemainder h c).2

/-- The normal form is literal on integer representatives, including nonunits. -/
theorem int_value {a b : ℕ} (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) (c d : ℤ) :
    row h κ η (c : ZMod (a*b)) (d : ZMod (a*b)) =
      if (c : ZMod a)=0 then κ (d : ZMod a)*η⁻¹ (c : ZMod b) else 0 := by
  simp only [row, map_intCast, Prod.fst_intCast, Prod.snd_intCast, axis, ite_mul, zero_mul]

/-- This is the already-verified genuine mixed row at every nontrivial second factor. -/
theorem mixed {a b : ℕ} (h : a.Coprime b) (hb : 1 < b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b) : row h κ η = BoundaryMixedFourier.row h κ η := by
  funext c d
  exact congrArg (fun z => axis κ (ZMod.chineseRemainder h c).1
    (ZMod.chineseRemainder h d).1 * z)
    (BoundaryMixedFourier.transverse_eq hb η _ _).symm

/-- Genuine tensor rows regroup all axis factors and all transverse factors.
The two total moduli are equal by commutativity; integer representatives avoid
arbitrary transport choices. This includes modulus-one factors. -/
theorem regroup {a₁ a₂ b₁ b₂ : ℕ}
    (h₁ : a₁.Coprime b₁) (h₂ : a₂.Coprime b₂)
    (hA : a₁.Coprime a₂) (hB : b₁.Coprime b₂)
    (hT : (a₁*b₁).Coprime (a₂*b₂)) (hS : (a₁*a₂).Coprime (b₁*b₂))
    (κ : DirichletCharacter ℂ (a₁*a₂)) (η : DirichletCharacter ℂ (b₁*b₂)) (c d : ℤ) :
    BoundaryAtomTensor.value hT
      (fun cd => row h₁ (leftFactor (ZMod.chineseRemainder hA) κ)
        (leftFactor (ZMod.chineseRemainder hB) η) cd.1 cd.2)
      (fun cd => row h₂ (rightFactor (ZMod.chineseRemainder hA) κ)
        (rightFactor (ZMod.chineseRemainder hB) η) cd.1 cd.2)
      ((c : ZMod ((a₁*b₁)*(a₂*b₂))), (d : ZMod ((a₁*b₁)*(a₂*b₂)))) =
      row hS κ η (c : ZMod ((a₁*a₂)*(b₁*b₂))) (d : ZMod ((a₁*a₂)*(b₁*b₂))) := by
  simp only [BoundaryAtomTensor.value, map_intCast, Prod.fst_intCast, Prod.snd_intCast]
  rw [int_value, int_value, int_value, CharacterCRT.factorization (ZMod.chineseRemainder hA) κ,
    CompleteCharacterSumCRT.inverse_factorization hB η]
  simp only [map_intCast, Prod.fst_intCast, Prod.snd_intCast]
  have hz : (c : ZMod (a₁*a₂)) = 0 ↔ (c : ZMod a₁) = 0 ∧ (c : ZMod a₂) = 0 := by
    constructor
    · intro hc
      have hh := congrArg (ZMod.chineseRemainder hA) hc
      simpa only [map_intCast, map_zero, Prod.ext_iff, Prod.fst_intCast,
        Prod.snd_intCast, Prod.fst_zero, Prod.snd_zero] using hh
    · rintro ⟨hc₁,hc₂⟩
      apply (ZMod.chineseRemainder hA).injective
      simp only [map_intCast, map_zero]
      exact Prod.ext hc₁ hc₂
  by_cases hc₁ : (c : ZMod a₁)=0 <;> by_cases hc₂ : (c : ZMod a₂)=0 <;>
    simp only [hz, hc₁, hc₂, and_self, and_false, and_true, ite_true, ite_false, zero_mul, mul_zero]
  ring

/-- A modulus-one transverse factor leaves the genuine axis row. -/
theorem right_one {a : ℕ} (h : a.Coprime 1) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ 1) (c d : ℤ) :
    row h κ η (c : ZMod (a*1)) (d : ZMod (a*1)) =
      axis κ (c : ZMod a) (d : ZMod a) := by
  have he : η⁻¹ (c : ZMod 1) = 1 := by
    rw [Subsingleton.elim (c : ZMod 1) 1, map_one]
  rw [int_value]
  simp only [he, mul_one, axis]

/-- A modulus-one axis factor leaves the inverse character in the transverse coordinate. -/
theorem left_one {b : ℕ} (h : Nat.Coprime 1 b) (κ : DirichletCharacter ℂ 1)
    (η : DirichletCharacter ℂ b) (c d : ℤ) :
    row h κ η (c : ZMod (1*b)) (d : ZMod (1*b)) = η⁻¹ (c : ZMod b) := by
  have he : κ (d : ZMod 1) = 1 := by
    rw [Subsingleton.elim (d : ZMod 1) 1, map_one]
  have hc : (c : ZMod 1) = 0 := Subsingleton.elim _ _
  rw [int_value]
  simp only [hc, ite_true, he, one_mul]

end DirichletWeylBound.BoundarySeparatedRow
