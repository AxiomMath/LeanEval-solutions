module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AxisTwistCharacters
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomScalarLocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundarySeparatedRow

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.PureAxisInducing
open Complex AxisTwistCharacters

/-- The extreme even inducing pair is explicit and fits the exact original level. -/
theorem data {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    (1 : DirichletCharacter ℂ q)*χ^2=χ^2 ∧
      character χ=(1 : DirichletCharacter ℂ q)*(χ^2)⁻¹ ∧
      (1 : DirichletCharacter ℂ q).conductor*(χ^2).conductor ∣ q ∧
      (1 : DirichletCharacter ℂ q).Even ∧ (χ^2).Even := by
  refine ⟨one_mul _,?_,?_,InducingPairData.one_even q,InducingPairData.square_even χ⟩
  · change χ⁻¹^2 = _
    simp only [one_mul,inv_pow]
  · simpa only [DirichletCharacter.conductor_one,one_mul] using (χ^2).conductor_dvd_level

/-- The actual scalar denominator character is admissible with mu=1 and nu=chi². -/
theorem admissible {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    InducingPairData.Admissible χ (character χ) :=
  ⟨1,χ^2,(data χ).1,(data χ).2.1,(data χ).2.2.1,(data χ).2.2.2.1,(data χ).2.2.2.2⟩

/-- The primitive inverse-pair twist is literally the original character. -/
theorem twist {q : ℕ} (χ : DirichletCharacter ℂ q) : χ*(1 : DirichletCharacter ℂ q)⁻¹=χ := by
  simp only [inv_one,mul_one]

/-- The genuine pure-axis row carries its actual scalar character. -/
theorem hasCharacter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    BoundaryScalarProjection.HasCharacter (character χ)
      (fun cd=>BoundaryPartialFourierDecomposition.axis (character χ) cd.1 cd.2) :=
  BoundaryAtomScalarLocal.axis_character _

/-- The genuine empty transverse factor in the separated normal form is this axis row. -/
theorem separated {q : ℕ} (h : q.Coprime 1) (χ : DirichletCharacter ℂ q)
    (η : DirichletCharacter ℂ 1) (c d : ℤ) :
    BoundarySeparatedRow.row h (character χ) η (c : ZMod (q*1)) (d : ZMod (q*1)) =
      BoundaryPartialFourierDecomposition.axis (character χ) (c : ZMod q) (d : ZMod q) :=
  BoundarySeparatedRow.right_one h _ η c d

/-- At modulus one the true pure-axis atom is the constant-one row. -/
theorem modulus_one (χ : DirichletCharacter ℂ 1) (c d : ZMod 1) :
    BoundaryPartialFourierDecomposition.axis (character χ) c d = 1 := by
  rw [Subsingleton.elim c 0,Subsingleton.elim d 1]
  simp only [BoundaryPartialFourierDecomposition.axis,ite_true,map_one]

end DirichletWeylBound.PureAxisInducing
