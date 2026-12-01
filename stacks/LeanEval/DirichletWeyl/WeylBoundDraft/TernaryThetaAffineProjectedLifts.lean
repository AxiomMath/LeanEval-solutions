module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernels
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineLiftWeil

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedLifts
open UpperHalfPlane MeasureTheory CongruenceSubgroup HyperbolicQuotient
open TernaryThetaAffineCoordinates TernaryThetaAffineIndex TernaryThetaRectangularDiscriminant
open TernaryThetaAffineSourceSpace TernaryThetaPrincipalDomain TernaryThetaDomainPairing
open TernaryThetaHalfComponentIntegrability TernaryThetaSelectedDilation
open TernaryThetaFourierInversion TernaryThetaCosetTranslation

lemma integrable_project (N : ℕ) [NeZero N] (f : ℍ→Residues (width N) (period N)→ℂ)
    (μ : Measure ℍ) (hf : ∀r,Integrable (fun z=>f z r) μ) (r : Residues (width N) (period N)) :
    Integrable (fun z=>project N (f z) r) μ := by
  change Integrable (fun z=>(Fintype.card (image N):ℂ)⁻¹*∑h : image N,f z (h.val r)) μ
  exact (integrable_finsetSum _ (fun h _=>hf (h.val r))).const_mul _

/-- Genuine finite sum/integral exchange for the actual source-image projector. -/
lemma integral_project (N : ℕ) [NeZero N] (f : ℍ→Residues (width N) (period N)→ℂ)
    (μ : Measure ℍ) (hf : ∀r,Integrable (fun z=>f z r) μ) (r : Residues (width N) (period N)) :
    (∫z,project N (f z) r ∂μ)=project N (fun s=>∫z,f z s ∂μ) r := by
  change (∫z,(Fintype.card (image N):ℂ)⁻¹*∑h : image N,f z (h.val r) ∂μ)=_
  rw [integral_const_mul,integral_finsetSum _ (fun h _=>hf (h.val r))]
  rfl

lemma odd_pairing_project (N : ℕ) [NeZero N] (F : ℍ→ℂ)
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    star (F z)*TernaryThetaAffineProjectedKernels.odd N r z τ=
      project N (fun s=>star (F z)*oddKernel (width N) (period N) s z τ) r := by
  change (star (F z) • project N (fun s=>oddKernel (width N) (period N) s z τ)) r=
    project N (star (F z) • (fun s=>oddKernel (width N) (period N) s z τ)) r
  rw [map_smul]

lemma even_pairing_project (N : ℕ) [NeZero N] (F : ℍ→ℂ)
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    star (F z)*TernaryThetaAffineProjectedKernels.even N r z τ=
      project N (fun s=>star (F z)*evenKernel (width N) (period N) s z τ) r := by
  change (star (F z) • project N (fun s=>evenKernel (width N) (period N) s z τ)) r=
    project N (star (F z) • (fun s=>evenKernel (width N) (period N) s z τ)) r
  rw [map_smul]

lemma odd_integrable (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (r : Residues (width N) (period N)) (τ : ℍ) :
    Integrable (fun z=>star (F z)*TernaryThetaAffineProjectedKernels.odd N r z τ)
      (volume.restrict (domain N)) := by
  simp_rw [odd_pairing_project]
  exact integrable_project N _ _ (fun s=>integrable_odd N (width N) (period N) F hF hd s τ) r

lemma even_integrable (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (r : Residues (width N) (period N)) (τ : ℍ) :
    Integrable (fun z=>star (F z)*TernaryThetaAffineProjectedKernels.even N r z τ)
      (volume.restrict (domain N)) := by
  simp_rw [even_pairing_project]
  exact integrable_project N _ _ (fun s=>integrable_even N (width N) (period N) F hF hd s τ) r

/-- Every projected source-invariant component uses the ORIGINAL domain and covering degree. -/
def odd (N : ℕ) [NeZero N] (F : ℍ→ℂ) (r : Residues (width N) (period N)) (τ : ℍ) : ℂ :=
  (coveringDegree N:ℂ)⁻¹*∫z in domain N,star (F z)*TernaryThetaAffineProjectedKernels.odd N r z τ

def even (N : ℕ) [NeZero N] (F : ℍ→ℂ) (r : Residues (width N) (period N)) (τ : ℍ) : ℂ :=
  (coveringDegree N:ℂ)⁻¹*∫z in domain N,star (F z)*TernaryThetaAffineProjectedKernels.even N r z τ

lemma odd_components (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (r : Residues (width N) (period N)) (τ : ℍ) :
    odd N F r τ=project N (fun s=>TernaryThetaHalfComponentLift.odd N (width N) (period N) F s τ) r := by
  unfold odd
  simp_rw [odd_pairing_project]
  rw [integral_project N _ _ (fun s=>integrable_odd N (width N) (period N) F hF hd s τ)]
  change ((coveringDegree N:ℂ)⁻¹ • project N _) r=project N ((coveringDegree N:ℂ)⁻¹ • _) r
  rw [map_smul]

lemma even_components (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (r : Residues (width N) (period N)) (τ : ℍ) :
    even N F r τ=project N (fun s=>TernaryThetaHalfComponentLift.even N (width N) (period N) F s τ) r := by
  unfold even
  simp_rw [even_pairing_project]
  rw [integral_project N _ _ (fun s=>integrable_even N (width N) (period N) F hF hd s τ)]
  change ((coveringDegree N:ℂ)⁻¹ • project N _) r=project N ((coveringDegree N:ℂ)⁻¹ • _) r
  rw [map_smul]

lemma odd_affine {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (τ : ℍ) :
    odd (q*q) F (residueIndex (q*q)) τ=TernaryThetaAffineOddLift.lift χ F τ := by
  unfold odd TernaryThetaAffineOddLift.lift TernaryThetaAffineOddDomainPairing.integral
  simp_rw [TernaryThetaAffineProjectedKernels.odd_affine χ]
  rfl

lemma even_affine {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (τ : ℍ) :
    even (q*q) F (residueIndex (q*q)) τ=TernaryThetaAffineEvenLift.lift χ F τ := by
  unfold even TernaryThetaAffineEvenLift.lift TernaryThetaAffineEvenLift.integral
  simp_rw [TernaryThetaAffineProjectedKernels.even_affine χ]
  rfl

lemma odd_S (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (r : Residues (width N) (period N)) (τ : ℍ) :
    odd N F r (inverted τ)=TernaryThetaRectangularVectorPoisson.normalizedSFactor (width N) (period N) τ*
      S N (fun s=>odd N F s τ) r := by
  simp_rw [odd_components N F hF hd]
  have he : (fun s=>TernaryThetaHalfComponentLift.odd N (width N) (period N) F s (inverted τ))=
      TernaryThetaRectangularVectorPoisson.normalizedSFactor (width N) (period N) τ •
        S N (fun s=>TernaryThetaHalfComponentLift.odd N (width N) (period N) F s τ) := by
    funext s
    exact TernaryThetaHalfComponentLift.odd_S N (width N) (period N) F hF hd s τ
  rw [he,map_smul,←S_project]
  rfl

lemma even_S (N : ℕ) [NeZero N] (F : ℍ→ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
    (r : Residues (width N) (period N)) (τ : ℍ) :
    even N F r (inverted τ)=TernaryThetaRectangularEvenPoisson.normalizedSFactor (width N) (period N) τ*
      S N (fun s=>even N F s τ) r := by
  simp_rw [even_components N F hF hd]
  have he : (fun s=>TernaryThetaHalfComponentLift.even N (width N) (period N) F s (inverted τ))=
      TernaryThetaRectangularEvenPoisson.normalizedSFactor (width N) (period N) τ •
        S N (fun s=>TernaryThetaHalfComponentLift.even N (width N) (period N) F s τ) := by
    funext s
    exact TernaryThetaHalfComponentLift.even_S N (width N) (period N) F hF hd s τ
  rw [he,map_smul,←S_project]
  rfl

lemma odd_T (N : ℕ) [NeZero N] (F : ℍ→ℂ) (r : Residues (width N) (period N)) (τ : ℍ) :
    odd N F r (translate τ)=T N (fun s=>odd N F s τ) r := by
  unfold odd
  simp_rw [TernaryThetaAffineProjectedKernels.odd_T]
  change _* (∫z in domain N,star (F z)*(TernaryThetaRectangularVectorTranslation.tPhase _ _ r*
    TernaryThetaAffineProjectedKernels.odd N r z τ))=_
  simp_rw [mul_left_comm (star (F _))]
  rw [integral_const_mul]
  change (coveringDegree N:ℂ)⁻¹*(TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r*_)=
    TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r*((coveringDegree N:ℂ)⁻¹*_)
  ring

lemma even_T (N : ℕ) [NeZero N] (F : ℍ→ℂ) (r : Residues (width N) (period N)) (τ : ℍ) :
    even N F r (translate τ)=T N (fun s=>even N F s τ) r := by
  unfold even
  simp_rw [TernaryThetaAffineProjectedKernels.even_T]
  change _* (∫z in domain N,star (F z)*(TernaryThetaRectangularVectorTranslation.tPhase _ _ r*
    TernaryThetaAffineProjectedKernels.even N r z τ))=_
  simp_rw [mul_left_comm (star (F _))]
  rw [integral_const_mul]
  change (coveringDegree N:ℂ)⁻¹*(TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r*_)=
    TernaryThetaRectangularVectorTranslation.tPhase (width N) (period N) r*((coveringDegree N:ℂ)⁻¹*_)
  ring

end DirichletWeylBound.TernaryThetaAffineProjectedLifts
