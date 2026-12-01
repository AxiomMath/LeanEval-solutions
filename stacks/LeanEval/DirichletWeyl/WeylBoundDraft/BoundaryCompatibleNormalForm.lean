module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryOddAtomNormalForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTRight
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCharacterCRTProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryCompatibleNormalForm
open Complex BoundaryAtomData BoundaryPartialFourierDecomposition
  BoundarySeparatedRow BoundaryCharacterCRTProduct

/-- A literal row has a separated CRT normal form, with exact total modulus. -/
def HasForm {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ZMod q × ZMod q → ℂ) : Prop :=
  ∃ a b, q=a*b ∧ ∃ (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b),
      (∀ c d : ℤ, K ((c : ZMod q), (d : ZMod q)) = row h κ η (c : ZMod (a*b)) (d : ZMod (a*b))) ∧
      ∀ z : ℤ, ((χ⁻¹)^2) (z : ZMod q) = κ (z : ZMod a)*η (z : ZMod b)

/-- The genuine inverse-square axis has the original character compatibility. -/
theorem axis_form {q : ℕ} (χ : DirichletCharacter ℂ q) :
    HasForm χ (fun cd => axis ((χ⁻¹)^2) cd.1 cd.2) := by
  refine ⟨q,1,by simp,Nat.coprime_one_right q,(χ⁻¹)^2,1,?_,?_⟩
  · intro c d
    exact (right_one _ _ 1 c d).symm
  · intro z
    rw [Subsingleton.elim (z : ZMod 1) 1, map_one, mul_one]

/-- The genuine inverse-square transverse row has the same character compatibility. -/
theorem transverse_form {q : ℕ} (hq : 1 < q) (χ : DirichletCharacter ℂ q) :
    HasForm χ (fun cd => transverse ((χ⁻¹)^2) cd.1 cd.2) := by
  refine ⟨1,q,by simp,Nat.coprime_one_left q,1,(χ⁻¹)^2,?_,?_⟩
  · intro c d
    rw [left_one]
    exact BoundaryMixedFourier.transverse_eq hq _ _ _
  · intro z
    rw [Subsingleton.elim (z : ZMod 1) 1, map_one, one_mul]

/-- Separated normal forms are closed under the actual tensor-atom operation. -/
theorem tensor {m n : ℕ} (h : m.Coprime n) (χ : DirichletCharacter ℂ (m*n)) {A : ZMod m × ZMod m → ℂ}
    {B : ZMod n × ZMod n → ℂ} (hA : HasForm (CharacterCRT.leftFactor (ZMod.chineseRemainder h) χ) A)
    (hB : HasForm (CharacterCRT.rightFactor (ZMod.chineseRemainder h) χ) B) :
    HasForm χ (BoundaryAtomTensor.value h A B) := by
  obtain ⟨a₁,b₁,rfl,h₁,κ₁,η₁,hA,cA⟩ := hA
  obtain ⟨a₂,b₂,rfl,h₂,κ₂,η₂,hB,cB⟩ := hB
  have hAA := Nat.Coprime.of_dvd (Nat.dvd_mul_right a₁ b₁) (Nat.dvd_mul_right a₂ b₂) h
  have hBB := Nat.Coprime.of_dvd (Nat.dvd_mul_left b₁ a₁) (Nat.dvd_mul_left b₂ a₂) h
  have hAB := Nat.Coprime.of_dvd (Nat.dvd_mul_right a₁ b₁) (Nat.dvd_mul_left b₂ a₂) h
  have hBA := Nat.Coprime.of_dvd (Nat.dvd_mul_left b₁ a₁) (Nat.dvd_mul_right a₂ b₂) h
  have hS : (a₁*a₂).Coprime (b₁*b₂) := (h₁.mul_right hAB).mul_left (hBA.symm.mul_right h₂)
  let κ := character (ZMod.chineseRemainder hAA) κ₁ κ₂
  let η := character (ZMod.chineseRemainder hBB) η₁ η₂
  refine ⟨a₁*a₂,b₁*b₂,by ring,hS,κ,η,?_,?_⟩
  · intro c d
    have hr := regroup h₁ h₂ hAA hBB h hS κ η c d
    simp only [κ, η, leftFactor_character, rightFactor_character] at hr
    simp only [BoundaryAtomTensor.value, map_intCast, Prod.fst_intCast, Prod.snd_intCast] at hr ⊢
    rw [hA, hB]
    exact hr
  · intro z
    rw [CharacterCRT.factorization (ZMod.chineseRemainder h) ((χ⁻¹)^2),
      BoundaryCRTSlice.inverse_square, BoundaryCRTRight.inverse_square]
    simp only [map_intCast, Prod.fst_intCast, Prod.snd_intCast]
    rw [cA, cB]
    simp only [κ, η, character_apply, map_intCast, Prod.fst_intCast, Prod.snd_intCast]
    ring

/-- Every genuine atom at odd level has a single separated normal form.
The exceptional modulus-four constructors are excluded by the explicit odd-level hypothesis. -/
theorem of_atom {q : ℕ} {χ : DirichletCharacter ℂ q} {K : ZMod q × ZMod q → ℂ}
    (hK : Atom q χ K) : Odd q → HasForm χ K := by
  induction hK with
  | one χ =>
      intro _
      refine ⟨1,1,rfl,Nat.coprime_one_left 1,1,1,?_,?_⟩
      · intro c d
        rw [left_one]
        rw [Subsingleton.elim (c : ZMod 1) 1, map_one]
      · intro z
        rw [Subsingleton.elim (z : ZMod 1) 1, map_one, map_one, one_mul]
  | prime_axis hp χ =>
      intro _
      exact axis_form _
  | prime_transverse hp χ =>
      intro _
      exact transverse_form hp.one_lt _
  | prime_square_axis hp hp2 χ hχ =>
      intro _
      exact axis_form _
  | prime_square_transverse hp hp2 χ hχ =>
      intro _
      apply transverse_form
      have := hp.one_lt
      nlinarith
  | four_zero χ =>
      rintro ⟨k,hk⟩
      omega
  | four_unit χ =>
      rintro ⟨k,hk⟩
      omega
  | four_middle χ =>
      rintro ⟨k,hk⟩
      omega
  | tensor h χ hA hB ihA ihB =>
      intro ho
      have hh := Nat.odd_mul.mp ho
      exact tensor h χ (ihA hh.1) (ihB hh.2)

/-- Compatibility uniquely identifies the grouped characters with the original CRT inverse squares. -/
theorem factors {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b))
    (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b)
    (hc : ∀ z : ℤ, ((χ⁻¹)^2) (z : ZMod (a*b)) = κ (z : ZMod a)*η (z : ZMod b)) :
    κ=((CharacterCRT.leftFactor (ZMod.chineseRemainder h) χ)⁻¹)^2 ∧
      η=((CharacterCRT.rightFactor (ZMod.chineseRemainder h) χ)⁻¹)^2 := by
  have he : (χ⁻¹)^2=character (ZMod.chineseRemainder h) κ η := by
    apply MulChar.ext'
    intro z
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective z
    simpa only [character_apply, map_intCast, Prod.fst_intCast, Prod.snd_intCast] using hc k
  have hA := congrArg (CharacterCRT.leftFactor (ZMod.chineseRemainder h)) he
  have hB := congrArg (CharacterCRT.rightFactor (ZMod.chineseRemainder h)) he
  rw [BoundaryCRTSlice.inverse_square, leftFactor_character] at hA
  rw [BoundaryCRTRight.inverse_square, rightFactor_character] at hB
  exact ⟨hA.symm,hB.symm⟩

end DirichletWeylBound.BoundaryCompatibleNormalForm
