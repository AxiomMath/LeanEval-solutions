module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteBoundaryDiagonal
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGlobalCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGlobalScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinGCDCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryLatticeAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteRowKernel

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.AllCuspGlobalBoundaryLaws

open Complex AllCuspGlobalCoefficient AllCuspLogPackets BinaryEpsteinGCDCoefficient
  BinaryLatticeAction AllCuspFiniteRowKernel KloostermanCosets CongruenceSubgroup

variable {q : ℕ} [NeZero q]

/-- The supplied global projected cusp coefficient obeys all three finite boundary laws. -/
theorem laws (χ : DirichletCharacter ℂ q) (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    let K := fun c d => ringCoefficient q (globalCoefficient χ j ψ) ![d,c]
    (∀ c d b, K c (c*b+d)=K c d) ∧
    (∀ (u : (ZMod q)ˣ) c d,
      K (((u⁻¹ : (ZMod q)ˣ) : ZMod q)*c) ((u : ZMod q)*d)=K c d*((χ⁻¹)^2) (u : ZMod q)) ∧
    (∀ a c d, K (a*c) (a*d)=ψ a*K c d) := by
  let B := ringCoefficient q (globalCoefficient χ j ψ)
  let K : ZMod q → ZMod q → ℂ := fun c d => B ![d,c]
  let κ : DirichletCharacter ℂ q := (χ⁻¹)^2
  have hk : ∀ (γ : Gamma0 q) (c d : ZMod q),
      K (c * (γ.val 0 0 : ZMod q) + d * (γ.val 1 0 : ZMod q))
        (c * (γ.val 0 1 : ZMod q) + d * (γ.val 1 1 : ZMod q)) =
          K c d * κ (Gamma0Map q γ) := by
    intro γ c d
    have h := global_right χ j ψ γ ![d,c]
    convert h using 1 <;>
      simp [K, B, κ, act, reduce_entry, nebentypus, Gamma0Map, add_comm]
  have hu := FiniteBoundaryDiagonal.unipotent K κ hk
  refine ⟨hu, FiniteBoundaryDiagonal.diagonal K κ hk hu, ?_⟩
  intro a c d
  convert AllCuspGlobalScaling.scaling χ j ψ a ![d,c] using 1
  congr 1

end DirichletWeylBound.AllCuspGlobalBoundaryLaws
