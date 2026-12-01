module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNonquadraticResidue
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBinaryEpstein
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinSpatial
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaModular

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspColumnPoleCancellation
open Classical Complex UpperHalfPlane AllCuspLogPackets
open BinaryThetaDecay BinaryThetaInversion BinaryEpsteinContinuation
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Exact total finite mass of the original binary coefficient, retaining its reversed coordinates. -/
lemma coefficient_sum (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    (∑ a,AllCuspBinaryEpstein.coefficient χ i j ψ a)=
      ∑ c : ZMod q,PeriodicRowLFunction.mass ⟨q,NeZero.pos q⟩
        (FiniteRowCharacterProjection.project ⟨q,NeZero.pos q⟩ (AllCuspFiniteRowKernel.rowKernel (q:=q) χ i j) ψ) c := by
  let P := FiniteRowCharacterProjection.project ⟨q,NeZero.pos q⟩
    (AllCuspFiniteRowKernel.rowKernel (q:=q) χ i j) ψ
  have he : (∑ a,AllCuspBinaryEpstein.coefficient χ i j ψ a)=∑ v : Fin 2→ZMod q,P (v 1) (v 0) :=
    (BinaryResidueAction.residuesEquiv q).sum_comp (fun v=>P (v 1) (v 0))
  rw [he,←Equiv.sum_comp (finTwoArrowEquiv (ZMod q)).symm]
  simp only [finTwoArrowEquiv_symm_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma dual_zeroTerm (hχ : χ^2≠1) (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    zeroTerm q (transform q (AllCuspBinaryEpstein.coefficient χ i j ψ))=0 := by
  rw [BinaryThetaModular.zeroTerm_transform,coefficient_sum]
  exact AllCuspNonquadraticResidue.projected_mass_zero χ hχ i j ψ

/-- The genuine normalized theta completion has no pole at one for the nonquadratic original row. -/
lemma completed_eq (hχ : χ^2≠1) (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (z : ℍ) (s : ℂ) :
    completed q (AllCuspBinaryEpstein.coefficient χ i j ψ) z s=
      entire q (AllCuspBinaryEpstein.coefficient χ i j ψ) z s-
        (1/s)*zeroTerm q (AllCuspBinaryEpstein.coefficient χ i j ψ) := by
  rw [BinaryEpsteinContinuation.completed_eq,dual_zeroTerm χ hχ,mul_zero,sub_zero]

lemma analyticAt_completed (hχ : χ^2≠1) (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (z : ℍ) {s : ℂ} (hs : s≠0) :
    AnalyticAt ℂ (completed q (AllCuspBinaryEpstein.coefficient χ i j ψ) z) s := by
  change AnalyticAt ℂ (fun w=>completed q (AllCuspBinaryEpstein.coefficient χ i j ψ) z w) s
  simp_rw [completed_eq χ hχ]
  exact ((differentiable_entire q _ z).analyticAt s).sub
    ((analyticAt_const.div analyticAt_id hs).mul analyticAt_const)

lemma continuousAt_completed (hχ : χ^2≠1) (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (z : ℍ) {s : ℂ} (hs : s≠0) :
    ContinuousAt (fun p : ℍ × ℂ=>completed q (AllCuspBinaryEpstein.coefficient χ i j ψ) p.1 p.2) (z,s) := by
  simp_rw [completed_eq χ hχ]
  exact (BinaryEpsteinSpatial.continuous_entire q _).continuousAt.sub
    ((continuousAt_const.div continuousAt_snd hs).mul continuousAt_const)

end DirichletWeylBound.AllCuspColumnPoleCancellation
