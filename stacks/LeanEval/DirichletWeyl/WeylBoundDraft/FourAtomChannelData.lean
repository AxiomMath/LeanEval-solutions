module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourTensorChannelFactor
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourBoundaryAtomFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.OddAtomHeckeData

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourAtomChannelData
open Complex CharacterCRT FourBoundaryAtomFamily
variable {m : ℕ} [NeZero m]

/-- Every genuine odd atom supplies an actual original-q inducing pair and mode-independent
four-row factors, retaining the principal lifts and the original scalar denominator. -/
theorem data (h : (4:ℕ).Coprime m) (χ ψ : DirichletCharacter ℂ (4*m))
    (A : OddAtom h χ ψ) :
    ∃ μ ν : DirichletCharacter ℂ (4*m),μ*ν=χ^2 ∧ μ.conductor*ν.conductor∣4*m ∧ μ.Even ∧
      ∃ C : Fin 3→ℝ→ℂ,∀ (r : Fin 3) (t : ℝ) (n : ℕ) (hn : 0<n),
        AllCuspEvenAtomGram.factor χ ψ (value h χ ψ (r,A)) t n hn=
          C r t*EisensteinHecke.coefficient (4*m) (χ*μ⁻¹) t n := by
  obtain ⟨μ,ν,hpair,hlevel,hμ,S,hS⟩ := OddAtomHeckeData.atom (odd h) _ _ A.val A.property
  refine ⟨FourInducingLift.lift μ,FourInducingLift.lift ν,
    FourInducingLift.pair h χ μ ν hpair,FourInducingLift.level μ ν hlevel,
    InducingPairCRT.changeLevel_even _ μ hμ,
    (fun r t=>FourTensorChannelFactor.scalar ψ (rightFactor (ZMod.chineseRemainder h) ψ) (S t) t r),?_⟩
  intro r t n hn
  rw [FourInducingLift.twist h χ μ]
  exact FourTensorChannelFactor.factor h χ ψ _ _ A.val A.property.2.1 t n hn (S t)
    (hS t n hn).1 (hS t n hn).2 r

end DirichletWeylBound.FourAtomChannelData
