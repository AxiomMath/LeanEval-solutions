module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryCoefficientCovariance

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryFourierAxis
open Classical Complex Matrix Matrix.SpecialLinearGroup BinaryLatticeAction BinaryResidueAction
open BinaryThetaModular BinaryThetaInversion BinaryEpsteinGCDCoefficient BinarySymplecticAction
open AllCuspFiniteRowKernel
open scoped MatrixGroups
variable (q : ℕ) [NeZero q]

lemma action_mul (g h : SL(2,ℤ)) (a : Fin 2→Fin q) : action q h (action q g a)=action q (g*h) a := by
  apply (residuesEquiv q).injective
  simp only [residuesEquiv_action,act_mul,map_mul]

lemma pullback_mul (g h : SL(2,ℤ)) (A : (Fin 2→Fin q)→ℂ) :
    pullback q g (pullback q h A)=pullback q (h*g) A := by
  funext a
  simp only [pullback,action_mul,_root_.mul_inv_rev]

/-- The genuine symplectic Fourier transform, read in actual residue-ring coordinates. -/
lemma transform_ring (A : (Fin 2→Fin q)→ℂ) (v : Fin 2→ZMod q) :
    ringCoefficient q (transform q A) v=
      ∑ a : Fin 2→ZMod q,ringCoefficient q A a*ZMod.stdAddChar (omega v a) := by
  change (∑ a,A a*ZMod.stdAddChar
    (omega (residuesEquiv q ((residuesEquiv q).symm v)) (residuesEquiv q a)))=_
  rw [Equiv.apply_symm_apply,←(residuesEquiv q).sum_comp]
  simp only [ringCoefficient,Equiv.symm_apply_apply]

/-- The literal first-axis restriction is the negative-argument one-dimensional DFT of row mass. -/
lemma transform_axis (A : (Fin 2→Fin q)→ℂ) (d : ZMod q) :
    ringCoefficient q (transform q A) ![d,0]=
      ZMod.dft (fun c=>∑ e : ZMod q,ringCoefficient q A ![e,c]) (-d) := by
  rw [transform_ring,←Equiv.sum_comp (finTwoArrowEquiv (ZMod q)).symm]
  simp only [finTwoArrowEquiv_symm_apply,omega,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,zero_mul,sub_zero]
  rw [Fintype.sum_prod_type,Finset.sum_comm,ZMod.dft_apply]
  simp only [smul_eq_mul,mul_neg,neg_neg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro e _
  simp only [mul_comm]

lemma dft_even (Φ : ZMod q→ℂ) (hΦ : ∀ c,Φ (-c)=Φ c) (d : ZMod q) :
    ZMod.dft Φ (-d)=ZMod.dft Φ d := by
  rw [ZMod.dft_apply,ZMod.dft_apply]
  conv_lhs => rw [←Equiv.sum_comp (Equiv.neg (ZMod q))]
  simp only [Equiv.neg_apply,neg_mul_neg,hΦ]

lemma scalar_bottom (g : SL(2,ℤ)) (d : ZMod q) :
    PeriodicBoundaryFunction.scalar d (PeriodicBoundaryFunction.bottom (q:=q) g)=
      act (reduce q g) ![d,0] := by
  funext k
  fin_cases k <;> simp [PeriodicBoundaryFunction.scalar,PeriodicBoundaryFunction.bottom,act,reduce_entry]

end DirichletWeylBound.BinaryFourierAxis
