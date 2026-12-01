module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinGCDCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGlobalCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRowCharacterProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteRowKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryLatticeAction

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.AllCuspGlobalScaling

open Complex BinaryEpsteinGCDCoefficient AllCuspGlobalCoefficient AllCuspLogPackets BinaryThetaModular
  BinaryLatticeAction AllCuspFiniteRowKernel FiniteRowCharacterProjection

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The original global projected coefficient has the exact scalar character, including nonunits. -/
theorem scaling (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (a : ZMod q) (v : Fin 2 → ZMod q) :
    ringCoefficient q (globalCoefficient χ j ψ) (fun i => a * v i) =
      ψ a * ringCoefficient q (globalCoefficient χ j ψ) v := by
  rw [ringCoefficient_global, ringCoefficient_global, act_scale,
    ringCoefficient_project, ringCoefficient_project]
  exact project_scaling ⟨q, NeZero.pos q⟩ (rowKernel (q:=q) χ j j)
    (rowKernel_nonunit (q:=q) χ j j) ψ a _ _

/-- The supplied projected global coefficients vanish on every nonunit scalar multiple. -/
theorem nonunit (j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (a : ZMod q) (v : Fin 2 → ZMod q) (ha : ¬ IsUnit a) :
    ringCoefficient q (globalCoefficient χ j ψ) (fun i => a * v i) = 0 := by
  rw [scaling, ψ.map_nonunit ha, zero_mul]

end DirichletWeylBound.AllCuspGlobalScaling
