module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeBranch
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeCovariance

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeFactorization
open Matrix CongruenceSubgroup PrimeHeckeRepresentatives TernaryTraceZero
open FullThetaPrimeDual FullThetaPrimeBranch

lemma clear_action {N : ℕ} (g : Gamma0 N) (v : Fin 3→ℤ) :
    clear N (TernaryThetaAffineSourceDual.action g v)=conjugate g.val (clear N v) := by
  have hc := (TernaryThetaAffineSourceLattice.lower_mul g).symm
  ext i
  fin_cases i <;> simp [clear,TernaryThetaAffineSourceDual.action,conjugate,hc] <;> ring

lemma adjugate_rep (p : ℕ) (i : Index p) : (PrimeHeckeRepresentatives.matrix p i).adjugate=adjoint p i := by
  induction i using OnePoint.rec <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [Matrix.adjugate_fin_two,PrimeHeckeRepresentatives.matrix,adjoint]

variable (p : ℕ) [Fact p.Prime] {N : ℕ} (h : p.Coprime N)

lemma adjoint_factorization (g : Gamma0 N) (i : Index p) :
    ((g.val⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2)*adjoint p i=
      adjoint p (reindex p g.val i)*(((PrimeHeckeCovariance.gamma0 p h g i).val⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) := by
  have he := congrArg Matrix.adjugate (PrimeHeckeReduction.gamma_factorization p g.val i)
  change (g.val : Mat2).adjugate*adjoint p i=
    adjoint p (reindex p g.val i)*((PrimeHeckeCovariance.gamma0 p h g i).val : Mat2).adjugate
  simpa only [Matrix.adjugate_mul_distrib,adjugate_rep,PrimeHeckeCovariance.gamma0] using he.symm

/-- Exact original source Hecke factorization on the actual denominator-cleared polar dual. -/
lemma action_backward [NeZero N] (g : Gamma0 N) (i : Index p) (v : Fin 3→ℤ) :
    TernaryThetaAffineSourceDual.action g⁻¹ (backward p N v i)=
      backward p N (TernaryThetaAffineSourceDual.action (PrimeHeckeCovariance.gamma0 p h g i)⁻¹ v)
        (reindex p g.val i) := by
  apply clear_injective N
  rw [clear_action,clear_backward,clear_backward,clear_action]
  apply TernaryTraceZero.matrix_injective
  rw [matrix_conjugate,PrimeInverseNumerator.matrix_backward,
    PrimeInverseNumerator.matrix_backward,matrix_conjugate]
  simp only [Subgroup.coe_inv,inv_inv]
  change ((g.val⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2)*(adjoint p i*TernaryTraceZero.matrix (clear N v)*PrimeHeckeRepresentatives.matrix p i)*(g.val : Mat2)=
    adjoint p (reindex p g.val i)*((((PrimeHeckeCovariance.gamma0 p h g i).val⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2)*
      TernaryTraceZero.matrix (clear N v)*((PrimeHeckeCovariance.gamma0 p h g i).val : Mat2))*
      PrimeHeckeRepresentatives.matrix p (reindex p g.val i)
  have hf:=PrimeHeckeReduction.gamma_factorization p g.val i
  change ((PrimeHeckeCovariance.gamma0 p h g i).val : Mat2)*PrimeHeckeRepresentatives.matrix p (reindex p g.val i)=
    PrimeHeckeRepresentatives.matrix p i*(g.val : Mat2) at hf
  calc
    _ = (((g.val⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2)*adjoint p i)*TernaryTraceZero.matrix (clear N v)*
        (PrimeHeckeRepresentatives.matrix p i*(g.val : Mat2)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [adjoint_factorization p h,←hf];simp only [Matrix.mul_assoc]

end DirichletWeylBound.FullThetaPrimeFactorization
