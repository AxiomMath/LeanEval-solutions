module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinGCDCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryCoefficientCovariance
open Complex Matrix Matrix.SpecialLinearGroup BinaryLatticeAction BinaryResidueAction
open BinaryThetaModular BinaryThetaInversion BinaryEpsteinGCDCoefficient AllCuspFiniteRowKernel
open scoped MatrixGroups
variable (q : ℕ) [NeZero q]

lemma ringCoefficient_action (A : (Fin 2→Fin q)→ℂ) (g : SL(2,ℤ)) (a : Fin 2→Fin q) :
    ringCoefficient q A (act (reduce q g) (residuesEquiv q a))=A (action q g a) := by
  have he : reduce q g=Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) g := by
    ext i j
    rfl
  rw [he,←BinarySymplecticAction.residuesEquiv_action,ringCoefficient,Equiv.symm_apply_apply]

lemma ringCoefficient_pullback (A : (Fin 2→Fin q)→ℂ) (g : SL(2,ℤ)) (v : Fin 2→ZMod q) :
    ringCoefficient q (pullback q g A) v=ringCoefficient q A (act (reduce q g⁻¹) v) := by
  conv_rhs => rw [←(residuesEquiv q).apply_symm_apply v,ringCoefficient_action]
  rfl

lemma transform_smul (A : (Fin 2→Fin q)→ℂ) (c : ℂ) :
    transform q (c • A)=c • transform q A := by
  funext b
  simp only [transform,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

/-- The actual finite symplectic transform preserves each modular row eigenrelation. -/
lemma transform_eigen (A : (Fin 2→Fin q)→ℂ) (g : SL(2,ℤ)) (c : ℂ)
    (hA : ∀ v,ringCoefficient q A (act (reduce q g) v)=ringCoefficient q A v*c)
    (v : Fin 2→ZMod q) :
    ringCoefficient q (transform q A) (act (reduce q g) v)=ringCoefficient q (transform q A) v*c := by
  have h : pullback q g⁻¹ A=c • A := by
    funext a
    have ha := hA (residuesEquiv q a)
    rw [ringCoefficient_action,ringCoefficient,Equiv.symm_apply_apply] at ha
    simpa only [pullback,inv_inv,Pi.smul_apply,smul_eq_mul,mul_comm] using ha
  have ht : pullback q g⁻¹ (transform q A)=c • transform q A := by
    rw [←BinarySymplecticAction.transform_pullback,h,transform_smul]
  have hv := congrArg (fun B=>ringCoefficient q B v) ht
  rw [ringCoefficient_pullback,inv_inv] at hv
  simpa only [ringCoefficient,Pi.smul_apply,smul_eq_mul,mul_comm] using hv

lemma act_neg (g : SL(2,ZMod q)) (v : Fin 2→ZMod q) : act g (-v)= -(act g v) := by
  funext k
  fin_cases k <;> simp [act] <;> ring

lemma act_reduce_neg_one (v : Fin 2→ZMod q) : act (reduce q (-1)) v= -v := by
  funext k
  fin_cases k <;> simp [act,reduce_entry]

/-- Evenness of an actual finite residue weight is preserved by the true symplectic transform. -/
lemma transform_even (A : (Fin 2→Fin q)→ℂ)
    (hA : ∀ v,ringCoefficient q A (-v)=ringCoefficient q A v) (v : Fin 2→ZMod q) :
    ringCoefficient q (transform q A) (-v)=ringCoefficient q (transform q A) v := by
  have h := transform_eigen q A (-1) 1 (by simpa only [act_reduce_neg_one,mul_one] using hA) v
  simpa only [act_reduce_neg_one,mul_one] using h

end DirichletWeylBound.BinaryCoefficientCovariance
