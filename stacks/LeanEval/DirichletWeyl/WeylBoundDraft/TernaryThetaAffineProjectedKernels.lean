module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourceSpace
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourceCovariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineWeil

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedKernels
open UpperHalfPlane CongruenceSubgroup TernaryThetaAffineCoordinates TernaryThetaAffineIndex
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorTranslation
open TernaryThetaSelectedDilation TernaryThetaAffineSourceAction TernaryThetaAffineSourceSpace
open TernaryThetaFourierInversion TernaryThetaCosetTranslation

/-- Project the genuine full refined odd vector using the actual finite source image. -/
def odd (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  project N (fun s=>TernaryThetaRectangularVectorKernel.normalized (width N) (period N) s (halfSource z) τ) r

def even (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  project N (fun s=>TernaryThetaRectangularEvenKernel.normalized (width N) (period N) s (halfSource z) τ) r

lemma odd_mem_fixed (N : ℕ) [NeZero N] (z τ : ℍ) : (fun r=>odd N r z τ)∈fixed N := project_mem N _
lemma even_mem_fixed (N : ℕ) [NeZero N] (z τ : ℍ) : (fun r=>even N r z τ)∈fixed N := project_mem N _

/-- Every projected odd component is source invariant under the ORIGINAL Gamma0(N). -/
lemma odd_invariant {N : ℕ} [NeZero N] (g : Gamma0 N)
    (r : Residues (width N) (period N)) (z τ : ℍ) : odd N r (g.val • z) τ=odd N r z τ := by
  have he : (fun s=>TernaryThetaRectangularVectorKernel.normalized (width N) (period N) s (halfSource (g.val • z)) τ)=
      (fun s=>TernaryThetaRectangularVectorKernel.normalized (width N) (period N) (act g⁻¹ s) (halfSource z) τ) := by
    funext s
    have h := TernaryThetaAffineSourceCovariance.odd_covariance g (act g⁻¹ s) z τ
    rwa [←act_mul,mul_inv_cancel,act_one] at h
  unfold odd
  rw [he]
  exact congrFun (FinitePermutationProjector.project_pull (image N)
    (fun s=>TernaryThetaRectangularVectorKernel.normalized (width N) (period N) s (halfSource z) τ)
    ⟨representation N g⁻¹,⟨g⁻¹,rfl⟩⟩) r

lemma even_invariant {N : ℕ} [NeZero N] (g : Gamma0 N)
    (r : Residues (width N) (period N)) (z τ : ℍ) : even N r (g.val • z) τ=even N r z τ := by
  have he : (fun s=>TernaryThetaRectangularEvenKernel.normalized (width N) (period N) s (halfSource (g.val • z)) τ)=
      (fun s=>TernaryThetaRectangularEvenKernel.normalized (width N) (period N) (act g⁻¹ s) (halfSource z) τ) := by
    funext s
    have h := TernaryThetaAffineSourceCovariance.even_covariance g (act g⁻¹ s) z τ
    rwa [←act_mul,mul_inv_cancel,act_one] at h
  unfold even
  rw [he]
  exact congrFun (FinitePermutationProjector.project_pull (image N)
    (fun s=>TernaryThetaRectangularEvenKernel.normalized (width N) (period N) s (halfSource z) τ)
    ⟨representation N g⁻¹,⟨g⁻¹,rfl⟩⟩) r

lemma odd_affine {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    odd (q*q) (residueIndex (q*q)) z τ=TernaryThetaAffineOddFinite.normalized χ z τ := by
  rw [odd,project_affine,TernaryThetaAffineComponents.odd_normalized]

lemma even_affine {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    even (q*q) (residueIndex (q*q)) z τ=TernaryThetaAffineEvenFinite.normalized χ z τ := by
  rw [even,project_affine,TernaryThetaAffineComponents.even_normalized]

lemma odd_S (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) :
    odd N r z (inverted τ)=TernaryThetaRectangularVectorPoisson.normalizedSFactor (width N) (period N) τ*
      S N (fun s=>odd N s z τ) r := by
  have he : (fun s=>TernaryThetaRectangularVectorKernel.normalized (width N) (period N) s (halfSource z) (inverted τ))=
      TernaryThetaRectangularVectorPoisson.normalizedSFactor (width N) (period N) τ •
        S N (fun s=>TernaryThetaRectangularVectorKernel.normalized (width N) (period N) s (halfSource z) τ) := by
    funext s
    exact TernaryThetaRectangularVectorPoisson.normalized_S _ _ s _ τ
  unfold odd
  rw [he,map_smul,←S_project]
  rfl

lemma even_S (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) :
    even N r z (inverted τ)=TernaryThetaRectangularEvenPoisson.normalizedSFactor (width N) (period N) τ*
      S N (fun s=>even N s z τ) r := by
  have he : (fun s=>TernaryThetaRectangularEvenKernel.normalized (width N) (period N) s (halfSource z) (inverted τ))=
      TernaryThetaRectangularEvenPoisson.normalizedSFactor (width N) (period N) τ •
        S N (fun s=>TernaryThetaRectangularEvenKernel.normalized (width N) (period N) s (halfSource z) τ) := by
    funext s
    exact TernaryThetaRectangularEvenPoisson.normalized_S _ _ s _ τ
  unfold even
  rw [he,map_smul,←S_project]
  rfl

/-- Genuine even T law on every rectangular component. -/
lemma even_normalized_translate (M R : ℕ) [NeZero M] [NeZero R]
    (r : Residues M R) (z τ : ℍ) :
    TernaryThetaRectangularEvenKernel.normalized M R r z (translate τ)=
      tPhase M R r*TernaryThetaRectangularEvenKernel.normalized M R r z τ := by
  have ht (w : Fin 3→ℤ) : TernaryThetaRectangularEvenKernel.term M R r z (translate τ) w=
      tPhase M R r*TernaryThetaRectangularEvenKernel.term M R r z τ w := by
    simp only [TernaryThetaRectangularEvenKernel.term,TernaryThetaSchwartz.gaussian_apply,
      translate_re,translate_im,TernaryThetaCosetTranslation.scalarTerm_translate,TernaryThetaRectangularVectorTranslation.tPhase_point]
  simp only [TernaryThetaRectangularEvenKernel.normalized,translate_im,TernaryThetaRectangularEvenKernel.raw,ht,tsum_mul_left]
  ring

lemma odd_T (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) :
    odd N r z (translate τ)=T N (fun s=>odd N s z τ) r := by
  have he : (fun s=>TernaryThetaRectangularVectorKernel.normalized (width N) (period N) s (halfSource z) (translate τ))=
      T N (fun s=>TernaryThetaRectangularVectorKernel.normalized (width N) (period N) s (halfSource z) τ) := by
    funext s
    exact normalized_translate _ _ s _ τ
  unfold odd
  rw [he,←T_project]

lemma even_T (N : ℕ) [NeZero N] (r : Residues (width N) (period N)) (z τ : ℍ) :
    even N r z (translate τ)=T N (fun s=>even N s z τ) r := by
  have he : (fun s=>TernaryThetaRectangularEvenKernel.normalized (width N) (period N) s (halfSource z) (translate τ))=
      T N (fun s=>TernaryThetaRectangularEvenKernel.normalized (width N) (period N) s (halfSource z) τ) := by
    funext s
    exact even_normalized_translate _ _ s _ τ
  unfold even
  rw [he,←T_project]

end DirichletWeylBound.TernaryThetaAffineProjectedKernels
