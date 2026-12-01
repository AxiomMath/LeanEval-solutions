module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompletedCharacter

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspReferenceChange
open Complex UpperHalfPlane Matrix Matrix.SpecialLinearGroup AllCuspLogPackets
open AllCuspFiniteRowKernel FiniteTopRowAction AllCuspBinaryEpstein
open FiniteRowCharacterProjection BinaryThetaModular BinaryResidueAction MultidimensionalPoisson
open scoped MatrixGroups ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual integral change between two unscaled cusp reference matrices. -/
def rightBetween (i k : SingularCusp χ) : SL(2,ℤ) :=
  (RationalCuspAtlas.matrix k.val)⁻¹*RationalCuspAtlas.matrix i.val

lemma rightBetween_inv (i k : SingularCusp χ) : (rightBetween χ i k)⁻¹=rightBetween χ k i := by
  unfold rightBetween
  group

lemma conjugate_right (i j k : SingularCusp χ) (M : Matrix (Fin 2) (Fin 2) (ZMod q)) :
    conjugateFinite χ i j (M*(reduce q (rightBetween χ i k)).val)=conjugateFinite χ k j M := by
  have h : rightBetween χ i k*(RationalCuspAtlas.matrix i.val)⁻¹=
      (RationalCuspAtlas.matrix k.val)⁻¹ := by unfold rightBetween;group
  have hm := congrArg (fun g : SL(2,ℤ)=>(reduce q g).val) h
  simp only [map_mul,Matrix.SpecialLinearGroup.coe_mul] at hm
  unfold conjugateFinite
  rw [Matrix.mul_assoc,Matrix.mul_assoc,hm,Matrix.mul_assoc]

lemma rowKernel_right (i j k : SingularCusp χ) (c d : ZMod q) :
    rowKernel χ i j (rowMul (reduce q (rightBetween χ i k)) (c,d)).1
      (rowMul (reduce q (rightBetween χ i k)) (c,d)).2=rowKernel χ k j c d := by
  calc
    _ = ∑ p : FiniteTopRows.Row c d,finiteWeight χ (conjugateFinite χ i j
        (!![p.val.1,p.val.2;c,d]*(reduce q (rightBetween χ i k)).val)) :=
      sum_right (fun M=>finiteWeight χ (conjugateFinite χ i j M)) _ c d
    _ = _ := by simp only [conjugate_right,rowKernel]

lemma project_right (i j k : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (c d : ZMod q) :
    project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ i j) ψ
      (rowMul (reduce q (rightBetween χ i k)) (c,d)).1
      (rowMul (reduce q (rightBetween χ i k)) (c,d)).2=
    project ⟨q,NeZero.pos q⟩ (rowKernel (q:=q) χ k j) ψ c d := by
  have he (u : (ZMod q)ˣ) :
      rowKernel χ i j ((u⁻¹:(ZMod q)ˣ)*(rowMul (reduce q (rightBetween χ i k)) (c,d)).1)
        ((u⁻¹:(ZMod q)ˣ)*(rowMul (reduce q (rightBetween χ i k)) (c,d)).2)=
      rowKernel χ k j ((u⁻¹:(ZMod q)ˣ)*c) ((u⁻¹:(ZMod q)ˣ)*d) := by
    convert rowKernel_right χ i j k (((u⁻¹:(ZMod q)ˣ):ZMod q)*c)
      (((u⁻¹:(ZMod q)ˣ):ZMod q)*d) using 1 <;> congr 1 <;> dsimp [rowMul] <;> ring
  unfold project
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  change (ZMod q)ˣ at u
  exact congrArg (fun v : ℂ=>ψ (u:ZMod q)*v) (he u)

lemma coefficient_act (i j k : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (n : Fin 2→ℤ) :
    coefficient χ i j ψ (residues 2 q (BinaryLatticeAction.act (rightBetween χ i k) n))=
      coefficient χ k j ψ (residues 2 q n) := by
  have h := project_right χ i j k ψ (n 1:ZMod q) (n 0:ZMod q)
  simpa [coefficient,BinaryThetaInversion.residue_cast,rowMul,BinaryLatticeAction.act,reduce_entry,add_comm] using h

lemma pullback_coefficient (i j k : SingularCusp χ) (ψ : DirichletCharacter ℂ q) :
    pullback q (rightBetween χ k i) (coefficient χ i j ψ)=coefficient χ k j ψ := by
  funext a
  rw [show a=residues 2 q (fun l=>((a l).val:ℤ)) from (residues_lift q a).symm]
  simp only [pullback,rightBetween_inv,action_residues,coefficient_act]

lemma completed_change (i j k : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (z : ℍ) (s : ℂ) :
    AllCuspBinaryEpstein.completed χ i j ψ (rightBetween χ k i • z) s=
      AllCuspBinaryEpstein.completed χ k j ψ z s := by
  unfold AllCuspBinaryEpstein.completed
  rw [BinaryThetaModular.completed_covariance,pullback_coefficient]

/-- The continued global column is independent of the auxiliary input-cusp reference. -/
lemma globalCompleted_independent (i j k : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (z : ℍ) (s : ℂ) :
    AllCuspCompletedCharacter.globalCompleted χ i j ψ z s=
      AllCuspCompletedCharacter.globalCompleted χ k j ψ z s := by
  unfold AllCuspCompletedCharacter.globalCompleted AllCuspCompletedCharacter.corrected
  have hz : (RationalCuspAtlas.matrix i.val)⁻¹ • z=
      rightBetween χ k i • ((RationalCuspAtlas.matrix k.val)⁻¹ • z) := by
    simp only [rightBetween,←mul_smul,mul_assoc,mul_inv_cancel,mul_one]
  rw [hz,completed_change]

end DirichletWeylBound.AllCuspReferenceChange
