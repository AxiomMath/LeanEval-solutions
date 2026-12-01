module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryRowSpaceCRT
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGlobalBoundaryLaws
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGlobalCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinGCDCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.AllCuspBoundaryRowSpace

open Complex AllCuspGlobalCoefficient AllCuspLogPackets BinaryEpsteinGCDCoefficient
  BoundaryRowSpace CharacterCRT

/-- Literal original projected cusp coefficients belong to the full finite boundary-law subspace. -/
theorem mem {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    (fun cd : ZMod q × ZMod q => ringCoefficient q (globalCoefficient χ j ψ) ![cd.2,cd.1]) ∈
      space χ ψ := AllCuspGlobalBoundaryLaws.laws χ j ψ

/-- Exact original cusp data split as a finite sum of local rows satisfying all original laws. -/
theorem decompose {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (χ : DirichletCharacter ℂ (m*n)) (j : SingularCusp χ)
    (ψ : DirichletCharacter ℂ (m*n)) :
    let e := ZMod.chineseRemainder h
    ∃ (A : ZMod m × ZMod m → space (leftFactor e χ) (leftFactor e ψ))
      (B : ZMod m × ZMod m → space (rightFactor e χ) (rightFactor e ψ)),
      ∀ c d, ringCoefficient (m*n) (globalCoefficient χ j ψ) ![d,c] =
        ∑ i : ZMod m × ZMod m,
          (A i : ZMod m × ZMod m → ℂ) ((e c).1,(e d).1) *
          (B i : ZMod n × ZMod n → ℂ) ((e c).2,(e d).2) :=
  BoundaryRowSpaceCRT.decompose h χ ψ _ (mem χ j ψ)

end DirichletWeylBound.AllCuspBoundaryRowSpace
