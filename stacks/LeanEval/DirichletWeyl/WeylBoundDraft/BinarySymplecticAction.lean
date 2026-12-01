module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaModular
public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryFiniteFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinarySymplecticAction
open Complex Matrix Matrix.SpecialLinearGroup BinaryLatticeAction BinaryResidueAction
open BinaryThetaModular BinaryThetaInversion
open scoped MatrixGroups

/-- The literal alternating pairing on the fixed (d,c) coordinate order. -/
def omega {R : Type*} [CommRing R] (a b : Fin 2→R) : R := a 0*b 1-a 1*b 0

lemma omega_act {R : Type*} [CommRing R] (g : SL(2,R)) (a b : Fin 2→R) :
    omega (act g a) (act g b)=omega a b := by
  have hd : g 0 0*g 1 1-g 0 1*g 1 0=1 := by simpa only [Matrix.det_fin_two] using g.property
  dsimp [omega,act]
  linear_combination (a 0*b 1-a 1*b 0)*hd

variable (q : ℕ) [NeZero q]

lemma residuesEquiv_action (g : SL(2,ℤ)) (a : Fin 2→Fin q) :
    residuesEquiv q (action q g a)=act (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) g)
      (residuesEquiv q a) := by
  simp only [action,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

lemma omega_action (g : SL(2,ℤ)) (a b : Fin 2→Fin q) :
    omega (residuesEquiv q (action q g a)) (residuesEquiv q (action q g b))=
      omega (residuesEquiv q a) (residuesEquiv q b) := by
  rw [residuesEquiv_action,residuesEquiv_action,omega_act]

lemma action_inv (g : SL(2,ℤ)) (a : Fin 2→Fin q) : action q g⁻¹ (action q g a)=a := by
  rw [show a=MultidimensionalPoisson.residues 2 q (fun l=>((a l).val:ℤ)) from (residues_lift q a).symm]
  rw [action_residues,action_residues,act_mul,mul_inv_cancel,act_one]

lemma omega_right (g : SL(2,ℤ)) (a b : Fin 2→Fin q) :
    omega (residuesEquiv q b) (residuesEquiv q (action q g a))=
      omega (residuesEquiv q (action q g⁻¹ b)) (residuesEquiv q a) := by
  have h := omega_action q g (action q g⁻¹ b) a
  have hi : action q g (action q g⁻¹ b)=b := by
    simpa only [inv_inv] using action_inv q g⁻¹ b
  rw [hi] at h
  exact h

/-- The genuine finite symplectic transform commutes with every actual modular pullback. -/
lemma transform_pullback (g : SL(2,ℤ)) (A : (Fin 2→Fin q)→ℂ) :
    transform q (pullback q g A)=pullback q g (transform q A) := by
  funext b
  change (∑ a,(pullback q g A) a*ZMod.stdAddChar (omega (residuesEquiv q b) (residuesEquiv q a)))=
    ∑ a,A a*ZMod.stdAddChar (omega (residuesEquiv q (action q g⁻¹ b)) (residuesEquiv q a))
  conv_lhs => rw [←(action q g).sum_comp]
  simp only [pullback,action_inv,omega_right]

end DirichletWeylBound.BinarySymplecticAction
