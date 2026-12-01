module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCRTCharacters
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBoundaryRowSpace
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspResidueGram

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.FourNonprincipalBoundary
open Complex CharacterCRT
variable {m : ℕ} [NeZero m]

/-- The original full boundary laws force every nonprincipal-four scalar component to vanish. -/
theorem row_eq_zero (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (hψ : leftFactor (ZMod.chineseRemainder h) ψ≠1)
    (K : ZMod (4*m)×ZMod (4*m)→ℂ) (hK : K∈BoundaryRowSpace.space χ ψ) : K=0 := by
  funext cd
  change K cd=0
  by_contra hz
  apply hψ
  exact BoundaryCRTCharacters.left_four h χ ψ (fun c d=>K (c,d))
    hK.2.1 hK.2.2 ⟨cd.1,cd.2,hz⟩

/-- In particular the actual original projected cusp row, not an assumed replacement, is zero. -/
theorem cusp_row (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (hψ : leftFactor (ZMod.chineseRemainder h) ψ≠1) (j : AllCuspLogPackets.SingularCusp χ) :
    AllCuspResidueGram.row χ j ψ=0 :=
  row_eq_zero h χ ψ hψ _ (AllCuspBoundaryRowSpace.mem χ j ψ)

/-- The literal same-scalar original cusp Gram is zero in the nonprincipal-four case. -/
theorem matrix (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (hψ : leftFactor (ZMod.chineseRemainder h) ψ≠1) (x y : ZMod (4*m)×ZMod (4*m)) :
    AllCuspResidueGram.matrix χ ψ ψ x y=0 := by
  simp only [AllCuspResidueGram.matrix,cusp_row h χ ψ hψ,Pi.zero_apply,mul_zero,
    map_zero,Finset.sum_const_zero]

end DirichletWeylBound.FourNonprincipalBoundary
