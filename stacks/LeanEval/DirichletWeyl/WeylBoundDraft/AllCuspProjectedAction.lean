module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFiniteWeightAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspBinaryEpstein
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPrimitiveCovariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspProjectedAction
open Complex UpperHalfPlane AllCuspLogPackets AllCuspFiniteRowKernel AllCuspFiniteWeightAction
open FiniteRowCharacterProjection FiniteTopRowAction AllCuspBinaryEpstein
open BinaryResidueAction BinaryThetaModular MultidimensionalPoisson BinaryThetaInversion
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma project_right (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (γ : CongruenceSubgroup.Gamma0 q) (c d : ZMod q) :
    project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ
      (rowMul (reduce q (cuspRight χ i γ)) (c,d)).1
      (rowMul (reduce q (cuspRight χ i γ)) (c,d)).2=
    project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ c d*(χ⁻¹ (γ.val 1 1:ZMod q))^2 := by
  have he (u : (ZMod q)ˣ) :
      rowKernel χ i j ((u⁻¹:(ZMod q)ˣ)*(rowMul (reduce q (cuspRight χ i γ)) (c,d)).1)
        ((u⁻¹:(ZMod q)ˣ)*(rowMul (reduce q (cuspRight χ i γ)) (c,d)).2)=
      rowKernel χ i j ((u⁻¹:(ZMod q)ˣ)*c) ((u⁻¹:(ZMod q)ˣ)*d)*(χ⁻¹ (γ.val 1 1:ZMod q))^2 := by
    convert rowKernel_right χ i j γ (((u⁻¹:(ZMod q)ˣ):ZMod q)*c)
      (((u⁻¹:(ZMod q)ˣ):ZMod q)*d) using 1 <;> congr 1 <;> dsimp [rowMul] <;> ring
  unfold project
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  change (ZMod q)ˣ at u
  exact (congrArg (fun v : ℂ=>ψ (u:ZMod q)*v) (he u)).trans (mul_assoc _ _ _).symm

lemma coefficient_act (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (γ : CongruenceSubgroup.Gamma0 q) (n : Fin 2→ℤ) :
    coefficient χ i j ψ (residues 2 q (BinaryLatticeAction.act (cuspRight χ i γ) n))=
      coefficient χ i j ψ (residues 2 q n)*(χ⁻¹ (γ.val 1 1:ZMod q))^2 := by
  have h := project_right χ i j ψ γ (n 1:ZMod q) (n 0:ZMod q)
  simpa [coefficient,residue_cast,rowMul,BinaryLatticeAction.act,reduce_entry,add_comm] using h

/-- The exact finite-coordinate pullback of every actual projected cusp kernel is a scalar multiple. -/
lemma pullback_coefficient (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (γ : CongruenceSubgroup.Gamma0 q) :
    pullback q (cuspRight χ i γ) (coefficient χ i j ψ)=
      ((χ⁻¹ ((γ⁻¹).val 1 1:ZMod q))^2) • coefficient χ i j ψ := by
  funext a
  rw [show a=residues 2 q (fun k=>((a k).val:ℤ)) from (residues_lift q a).symm]
  simp only [pullback,←AllCuspPrimitiveCovariance.cuspRight_inv,action_residues,coefficient_act,
    Pi.smul_apply,smul_eq_mul,mul_comm]

/-- Genuine spatial covariance of the actual completed projected theta continuation, at every s. -/
lemma completed_covariance (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (γ : CongruenceSubgroup.Gamma0 q) (z : ℍ) (s : ℂ) :
    AllCuspBinaryEpstein.completed χ i j ψ (cuspRight χ i γ • z) s=
      (EffectiveNebentypus.character χ (HyperbolicQuotient.gamma0Projection q γ))⁻¹*
        AllCuspBinaryEpstein.completed χ i j ψ z s := by
  unfold AllCuspBinaryEpstein.completed
  rw [BinaryThetaModular.completed_covariance,pullback_coefficient,BinaryThetaScalar.completed_smul,
    AllCuspPrimitiveCovariance.inverse_character]

end DirichletWeylBound.AllCuspProjectedAction
