module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedDivisorHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomScalarLocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCharacterCRTProduct

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.MixedAtomScalar
open Complex MixedInducingPair CharacterCRT

/-- The CRT scalar character is exactly the ratio of the explicit inducing pair. -/
theorem character_eq {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b)) :
    BoundaryCharacterCRTProduct.character (ZMod.chineseRemainder h)
      (axisCharacter h χ) (transverseCharacter h χ)⁻¹ = psi h χ := by
  rw [eq_changeLevel_mul h (BoundaryCharacterCRTProduct.character (ZMod.chineseRemainder h)
    (axisCharacter h χ) (transverseCharacter h χ)⁻¹),BoundaryCharacterCRTProduct.leftFactor_character,
    BoundaryCharacterCRTProduct.rightFactor_character]
  simp only [psi,mu,nu,axisCharacter,transverseCharacter,inv_pow,inv_inv,map_inv]
  ac_rfl

/-- The exact mixed row has the same genuine scalar character used in its Dirichlet denominator. -/
theorem hasCharacter {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) :
    BoundaryScalarProjection.HasCharacter (psi h χ) (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) := by
  rw [←character_eq h χ]
  exact BoundaryCharacterCRTProduct.tensor_character _ _ _ _ _
    (BoundaryAtomScalarLocal.axis_character _) (BoundaryAtomScalarLocal.transverse_character _)

end DirichletWeylBound.MixedAtomScalar
