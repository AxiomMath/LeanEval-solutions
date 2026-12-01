module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeCoset

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeCorrection
open OnePoint CongruenceSubgroup PrimeHeckeRepresentatives
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaAffineSourceDual TernaryThetaAffineSourceAction
open FullThetaPrimeBranch FullThetaPrimeScalar FullThetaPrimeResidue FullThetaPrimeDiagonal FullThetaPrimeCoset
variable (p N : ℕ) (h : p.Coprime (2*N))

lemma backward_translation_commute (a : ℤ) (v : Fin 3→ℤ) :
    backward p N (action (KloostermanCosets.translationGamma0 N ((p:ℤ)*a)) v) ∞=
      action (KloostermanCosets.translationGamma0 N a) (backward p N v ∞) := by
  ext i
  fin_cases i <;> simp [backward,action,KloostermanCosets.translationGamma0,
    KloostermanCosets.translation,TernaryThetaAffineSourceLattice.lower] <;> ring

lemma beta_translation (a : ℤ) (r : Residues (width N) (period N)) :
    beta p N ∞ (act (KloostermanCosets.translationGamma0 N ((p:ℤ)*a)) r)=
      act (KloostermanCosets.translationGamma0 N a) (beta p N ∞ r) := by
  obtain ⟨v,rfl⟩ := residue_surjective (width N) (period N) r
  rw [act_residue,beta_residue,beta_residue,act_residue,backward_translation_commute]

lemma beta_gamma [NeZero N] (r : Residues (width N) (period N)) :
    beta p N ∞ (act (gamma p N h) r)=act (gamma p N h) (beta p N ∞ r) := by
  rw [beta_infty p N h,beta_infty p N h,←scalar_act,act_gamma,act_gamma]
  simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply]

/-- The branch correction still belongs to the ORIGINAL source group after conjugation. -/
def correction (i : Index p) : Gamma0 N :=
  i.elim 1 (fun b=>KloostermanCosets.translationGamma0 N ((p:ℤ)*(-(b.val:ℤ)))*gamma p N h)

lemma beta_correction [NeZero N] (i : Index p) (r : Residues (width N) (period N)) :
    beta p N ∞ (act (correction p N h i) r)=act (sourceFactor p N h i) (beta p N ∞ r) := by
  induction i using OnePoint.rec with
  | infty => simp only [correction,sourceFactor,OnePoint.elim_infty,act_one]
  | coe b =>
    change beta p N ∞ (act (KloostermanCosets.translationGamma0 N ((p:ℤ)*(-(b.val:ℤ)))*gamma p N h) r)=
      act (KloostermanCosets.translationGamma0 N (-(b.val:ℤ))*gamma p N h) (beta p N ∞ r)
    rw [act_mul,act_mul,beta_translation,beta_gamma]

end DirichletWeylBound.FullThetaPrimeCorrection
