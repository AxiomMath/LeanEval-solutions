module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspGlobalCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryFourierAxis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFourierBoundary
open Classical Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup AllCuspLogPackets
open AllCuspBinaryEpstein AllCuspFiniteRowKernel BinaryResidueAction AllCuspGlobalCoefficient
open BinaryThetaModular BinaryThetaInversion BinaryLatticeAction BinaryEpsteinGCDCoefficient
open BinaryCoefficientCovariance BinaryFourierAxis FiniteRowCharacterProjection PeriodicRowLFunction
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma global_pullback (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    pullback q (RationalCuspAtlas.matrix i.val) (globalCoefficient χ j ψ)=coefficient χ i j ψ := by
  rw [globalCoefficient,pullback_mul]
  exact AllCuspReferenceChange.pullback_coefficient χ j j i ψ

lemma transformed_axis (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (d : ZMod q) :
    ringCoefficient q (transform q (coefficient χ i j ψ)) ![d,0]=
      ZMod.dft (N:=q) (mass ⟨q,NeZero.pos q⟩ (project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ)) d := by
  rw [transform_axis]
  simp only [ringCoefficient_project,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  change ZMod.dft (N:=q) (mass ⟨q,NeZero.pos q⟩ _) (-d)=_
  exact dft_even q _ (FiniteRowParity.projected_mass_even ⟨q,NeZero.pos q⟩ _
    (AllCuspFiniteRowParity.row_even χ i j) ψ) d

/-- The exact transformed gcd coefficient at a true cusp is the original one-dimensional DFT row
mass. This preserves the original character projection and the positive symplectic sign convention. -/
lemma periodic_cusp (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (s : ℂ) :
    PeriodicBoundaryFunction.value (ringCoefficient q (transform q (globalCoefficient χ j ψ))) s
      (RationalCuspAtlas.matrix i.val)⁻¹=
      ZMod.LFunction (N:=q) (ZMod.dft (N:=q) (mass ⟨q,NeZero.pos q⟩
        (project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ))) (2*s) := by
  unfold PeriodicBoundaryFunction.value
  congr 1
  funext d
  rw [scalar_bottom,←ringCoefficient_pullback,←BinarySymplecticAction.transform_pullback,
    global_pullback,transformed_axis]

end DirichletWeylBound.AllCuspFourierBoundary
