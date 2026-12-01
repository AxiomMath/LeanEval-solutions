module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryLatticeAction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryResidueAction
open Matrix Matrix.SpecialLinearGroup BinaryThetaInversion MultidimensionalPoisson
open scoped MatrixGroups

variable (q : ℕ) [NeZero q]

/-- Actual equivalence between the original bounded residue coordinates and residue-ring vectors. -/
def residuesEquiv : (Fin 2→Fin q)≃(Fin 2→ZMod q) where
  toFun a i := ((a i).val:ZMod q)
  invFun a i := ⟨(a i).val,ZMod.val_lt (a i)⟩
  left_inv a := by funext i;apply Fin.ext;exact ZMod.val_natCast_of_lt (a i).isLt
  right_inv a := by funext i;exact ZMod.natCast_zmod_val (a i)

lemma residuesEquiv_apply (a : Fin 2→Fin q) (i : Fin 2) :
    residuesEquiv q a i=((a i).val:ZMod q) := rfl

lemma residuesEquiv_residues (n : Fin 2→ℤ) :
    residuesEquiv q (residues 2 q n)=fun i=>(n i:ZMod q) := by
  funext i
  exact residue_cast q n i

lemma residues_lift (a : Fin 2→Fin q) :
    residues 2 q (fun i=>((a i).val:ℤ))=a := by
  apply (residuesEquiv q).injective
  rw [residuesEquiv_residues]
  funext i
  simp only [residuesEquiv_apply,Int.cast_natCast]

/-- The actual finite-coordinate permutation induced by an integral modular matrix. -/
def action (g : SL(2,ℤ)) : (Fin 2→Fin q)≃(Fin 2→Fin q) :=
  (residuesEquiv q).trans ((BinaryLatticeAction.equivalence
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) g)).trans (residuesEquiv q).symm)

lemma action_residues (g : SL(2,ℤ)) (n : Fin 2→ℤ) :
    action q g (residues 2 q n)=residues 2 q (BinaryLatticeAction.act g n) := by
  apply (residuesEquiv q).injective
  simp only [action,Equiv.trans_apply,Equiv.apply_symm_apply,residuesEquiv_residues]
  change BinaryLatticeAction.act (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) g)
    (fun i=>(n i:ZMod q))=(fun i=>((BinaryLatticeAction.act g n i:ℤ):ZMod q))
  have he (i j : Fin 2) : (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) g) i j=
      (g i j:ZMod q) := rfl
  funext i
  fin_cases i <;> simp [BinaryLatticeAction.act,he]

end DirichletWeylBound.BinaryResidueAction
