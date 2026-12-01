module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeFactorization
public import LeanEval.DirichletWeyl.WeylBoundDraft.FullThetaPrimeCorrection
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteNormalizerProjector

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FullThetaPrimeNormalizer
open OnePoint CongruenceSubgroup PrimeHeckeRepresentatives
open TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
open TernaryThetaAffineSourceDual TernaryThetaAffineSourceAction TernaryThetaAffineSourceSpace
open FullThetaPrimeScalar FullThetaPrimeResidue FullThetaPrimeDiagonal FullThetaPrimeCoset
open FullThetaPrimeCorrection
variable (p N : ℕ) [Fact p.Prime] [NeZero N] (h : p.Coprime (2*N))

lemma act_beta (g : Gamma0 N) (i : Index p) (r : Residues (width N) (period N)) :
    act g⁻¹ (beta p N i r)=beta p N (reindex p g.val i)
      (act (PrimeHeckeCovariance.gamma0 p (h.of_dvd_right (dvd_mul_left N 2)) g i)⁻¹ r) := by
  obtain ⟨v,rfl⟩ := residue_surjective (width N) (period N) r
  rw [beta_residue,act_residue,act_residue,beta_residue,
    FullThetaPrimeFactorization.action_backward p (h.of_dvd_right (dvd_mul_left N 2))]

/-- An explicit original source-group witness for conjugation by the common branch. -/
def conjugateSource (g : Gamma0 N) : Gamma0 N :=
  correction p N h (reindex p g⁻¹.val ∞)*
    (PrimeHeckeCovariance.gamma0 p (h.of_dvd_right (dvd_mul_left N 2)) g⁻¹ ∞)⁻¹

lemma beta_conjugateSource (g : Gamma0 N) (r : Residues (width N) (period N)) :
    beta p N ∞ (act (conjugateSource p N h g) r)=act g (beta p N ∞ r) := by
  have he:=act_beta p N h g⁻¹ ∞ r
  rw [inv_inv] at he
  rw [conjugateSource,act_mul,beta_correction]
  exact (beta_sourceFactor p N h _ _).symm.trans he.symm

/-- The actual finite source image is stable under conjugation by beta-infinity. -/
lemma normalizes (k : image N) :
    (betaPerm p N h ∞)⁻¹*k.val*(betaPerm p N h ∞)∈image N := by
  obtain ⟨g,hg⟩ := k.property
  refine ⟨conjugateSource p N h g,?_⟩
  rw [←hg]
  apply Equiv.ext
  intro r
  change act (conjugateSource p N h g) r=
    (betaPerm p N h ∞).symm (act g (beta p N ∞ r))
  apply (betaPerm p N h ∞).injective
  rw [Equiv.apply_symm_apply]
  exact beta_conjugateSource p N h g r

include h in
/-- Every source branch induces the same exact projected residue transport. -/
lemma project_beta (i : Index p) (U : Residues (width N) (period N)→ℂ)
    (r : Residues (width N) (period N)) :
    project N (fun s=>U (beta p N i s)) r=project N U (beta p N ∞ r) := by
  simp_rw [beta_sourceFactor p N h i]
  exact FiniteNormalizerProjector.project_left_coset (image N) (betaPerm p N h ∞)
    (normalizes p N h) ⟨representation N (sourceFactor p N h i),⟨_,rfl⟩⟩ U r

/-- The determinant-p diagonal action remains explicit and commutes with the true projector. -/
lemma project_delta (U : Residues (width N) (period N)→ℂ)
    (r : Residues (width N) (period N)) :
    project N (fun s=>U (delta p N h s)) r=project N U (delta p N h r) := by
  have he:=project_beta p N h ∞ (fun s=>U ((scalar p N h).symm s)) r
  simp_rw [beta_infty p N h,Equiv.symm_apply_apply] at he
  rw [scalar_symm_project,Equiv.symm_apply_apply] at he
  exact he

end DirichletWeylBound.FullThetaPrimeNormalizer
