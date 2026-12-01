module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundarySeparatedRow
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCharacterCRTProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryOddAtomNormalForm
open Complex BoundaryAtomData BoundaryPartialFourierDecomposition
  BoundarySeparatedRow BoundaryCharacterCRTProduct

/-- A literal row has a separated CRT normal form, with exact total modulus. -/
def HasForm (q : ℕ) (K : ZMod q × ZMod q → ℂ) : Prop :=
  ∃ a b, q=a*b ∧ ∃ (h : a.Coprime b) (κ : DirichletCharacter ℂ a)
    (η : DirichletCharacter ℂ b), ∀ c d : ℤ,
      K ((c : ZMod q), (d : ZMod q)) = row h κ η (c : ZMod (a*b)) (d : ZMod (a*b))

/-- Every axis row includes the trivial transverse factor. -/
theorem axis_form {q : ℕ} (κ : DirichletCharacter ℂ q) :
    HasForm q (fun cd => axis κ cd.1 cd.2) := by
  refine ⟨q,1,by simp,Nat.coprime_one_right q,κ,1,?_⟩
  intro c d
  exact (right_one _ κ 1 c d).symm

/-- Every transverse row includes the trivial axis factor. -/
theorem transverse_form {q : ℕ} (hq : 1 < q) (κ : DirichletCharacter ℂ q) :
    HasForm q (fun cd => transverse κ cd.1 cd.2) := by
  refine ⟨1,q,by simp,Nat.coprime_one_left q,1,κ,?_⟩
  intro c d
  rw [left_one]
  exact BoundaryMixedFourier.transverse_eq hq κ _ _

/-- Separated normal forms are closed under the actual tensor-atom operation. -/
theorem tensor {m n : ℕ} (h : m.Coprime n) {A : ZMod m × ZMod m → ℂ}
    {B : ZMod n × ZMod n → ℂ} (hA : HasForm m A) (hB : HasForm n B) :
    HasForm (m*n) (BoundaryAtomTensor.value h A B) := by
  obtain ⟨a₁,b₁,rfl,h₁,κ₁,η₁,hA⟩ := hA
  obtain ⟨a₂,b₂,rfl,h₂,κ₂,η₂,hB⟩ := hB
  have hAA := Nat.Coprime.of_dvd (Nat.dvd_mul_right a₁ b₁) (Nat.dvd_mul_right a₂ b₂) h
  have hBB := Nat.Coprime.of_dvd (Nat.dvd_mul_left b₁ a₁) (Nat.dvd_mul_left b₂ a₂) h
  have hAB := Nat.Coprime.of_dvd (Nat.dvd_mul_right a₁ b₁) (Nat.dvd_mul_left b₂ a₂) h
  have hBA := Nat.Coprime.of_dvd (Nat.dvd_mul_left b₁ a₁) (Nat.dvd_mul_right a₂ b₂) h
  have hS : (a₁*a₂).Coprime (b₁*b₂) := (h₁.mul_right hAB).mul_left (hBA.symm.mul_right h₂)
  let κ := character (ZMod.chineseRemainder hAA) κ₁ κ₂
  let η := character (ZMod.chineseRemainder hBB) η₁ η₂
  refine ⟨a₁*a₂,b₁*b₂,by ring,hS,κ,η,?_⟩
  intro c d
  have hr := regroup h₁ h₂ hAA hBB h hS κ η c d
  simp only [κ, η, leftFactor_character, rightFactor_character] at hr
  simp only [BoundaryAtomTensor.value, map_intCast, Prod.fst_intCast, Prod.snd_intCast] at hr ⊢
  rw [hA, hB]
  exact hr

/-- Every genuine atom at odd level has a single separated normal form.
The exceptional modulus-four constructors are excluded by the explicit odd-level hypothesis. -/
theorem of_atom {q : ℕ} {χ : DirichletCharacter ℂ q} {K : ZMod q × ZMod q → ℂ}
    (hK : Atom q χ K) : Odd q → HasForm q K := by
  induction hK with
  | one χ =>
      intro _
      refine ⟨1,1,rfl,Nat.coprime_one_left 1,1,1,?_⟩
      intro c d
      rw [left_one]
      rw [Subsingleton.elim (c : ZMod 1) 1, map_one]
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
      exact tensor h (ihA hh.1) (ihB hh.2)

end DirichletWeylBound.BoundaryOddAtomNormalForm
