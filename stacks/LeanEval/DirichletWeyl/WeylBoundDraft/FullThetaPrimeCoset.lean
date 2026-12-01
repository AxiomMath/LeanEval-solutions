module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeDiagonal
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeCoset
open OnePoint CongruenceSubgroup PrimeHeckeRepresentatives
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaAffineSourceDual TernaryThetaAffineSourceAction
open FullThetaPrimeBranch FullThetaPrimeScalar FullThetaPrimeResidue FullThetaPrimeDiagonal
variable (p N : ℕ) (h : p.Coprime (2*N))

lemma delta_scalar (r : Residues (width N) (period N)) :
    delta p N h (scalar p N h r)=scalar p N h (delta p N h r) := by
  rcases r with ⟨a,b,c⟩
  simp [delta,scalar,unitMul,mul_assoc,mul_comm,mul_left_comm]

lemma alpha_infty (r : Residues (width N) (period N)) :
    alpha p N ∞ r=scalar p N h ((delta p N h).symm r) := by
  apply beta_injective p N h ∞
  rw [beta_alpha p N h,beta_infty,delta_scalar,Equiv.apply_symm_apply]

lemma gamma_beta [NeZero N] (r : Residues (width N) (period N)) :
    act (gamma p N h) (beta p N ∞ r)=alpha p N ∞ r := by
  rw [beta_infty,←scalar_act,act_gamma,Equiv.symm_apply_apply,alpha_infty]

lemma backward_translation (b : ZMod p) (v : Fin 3→ℤ) :
    backward p N v (b : Index p)=TernaryThetaAffineSourceDual.action
      (KloostermanCosets.translationGamma0 N (-(b.val:ℤ))) (forward p N v ∞) := by
  ext i
  fin_cases i <;> simp [backward,forward,TernaryThetaAffineSourceDual.action,
    KloostermanCosets.translationGamma0,KloostermanCosets.translation,TernaryThetaAffineSourceLattice.lower] <;> ring

lemma beta_coe (b : ZMod p) (r : Residues (width N) (period N)) :
    beta p N (b : Index p) r=act (KloostermanCosets.translationGamma0 N (-(b.val:ℤ))) (alpha p N ∞ r) := by
  obtain ⟨v,rfl⟩ := residue_surjective (width N) (period N) r
  rw [beta_residue,alpha_residue,act_residue,backward_translation]

/-- Every actual branch differs from the common diagonal action by an original source-group element. -/
def sourceFactor (i : Index p) : Gamma0 N :=
  i.elim 1 (fun b=>KloostermanCosets.translationGamma0 N (-(b.val:ℤ))*gamma p N h)

lemma beta_sourceFactor [NeZero N] (i : Index p) (r : Residues (width N) (period N)) :
    beta p N i r=act (sourceFactor p N h i) (beta p N ∞ r) := by
  induction i using OnePoint.rec with
  | infty => simp only [sourceFactor,OnePoint.elim_infty,act_one]
  | coe b =>
    change beta p N (b : Index p) r=act (KloostermanCosets.translationGamma0 N (-(b.val:ℤ))*gamma p N h) (beta p N ∞ r)
    rw [act_mul,gamma_beta,beta_coe]

end DirichletWeylBound.FullThetaPrimeCoset
