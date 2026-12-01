module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenOrbitPeriods
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenLiftCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineTransferConjugation
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualAffineFiniteTransfer
public import LeanEval.DirichletWeyl.WeylBoundDraft.EvenFiniteRationalTransfer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineEvenTransfer
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaEffectiveOrbits TernaryThetaPrincipalDomain
open TernaryThetaRationalSplitConjugacy AffineFiniteRationalTransfer
open TernaryThetaAffineEvenOrbitPeriods
variable {q : ℕ} [NeZero q]

open EvenFiniteRationalTransfer (baseEven)
open AffineTransferConjugation

lemma gaussian (χ : DirichletCharacter ℂ q) (v : ℝ) (w : Fiber (q*q) 0 1) (z : ℍ) :
    TernaryThetaAffineEvenGaussian.gaussian χ v w (real w • z)=
      AffineThetaFinite.indexed χ w.val*baseEven v z := by
  rw [TernaryThetaAffineEvenGaussian.gaussian,TernaryThetaRationalSplitGaussian.majorant]
  rfl

/-- Every actual affine even norm-one orbit also has trivial effective stabilizer. -/
lemma whole_period (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z) (w : Fiber (q*q) 0 1) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>star (F z)*TernaryThetaAffineEvenGaussian.gaussian χ v w z) ∧
      orbitPeriod χ 1 F v w=∫z : ℍ,star (F z)*TernaryThetaAffineEvenGaussian.gaussian χ v w z := by
  have h := (orbit_period χ 1 F hF hd hI w v hv).1
  have hm : (volume : Measure ℍ).restrict (RelativePrincipalDomain.domain (group (q*q))
      (MulAction.stabilizer (group (q*q)) w))=volume :=
    Measure.restrict_eq_self_of_ae_mem (TernaryThetaAllSplitPeriods.ae_domain w)
  constructor
  · rwa [IntegrableOn,hm] at h
  · unfold orbitPeriod
    rw [hm]

/-- Genuine change of variables retains the actual rational translate and character weight. -/
lemma translated_period (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z)
    (w : Fiber (q*q) 0 1) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>AffineThetaFinite.indexed χ w.val*star (F (real w • z))*baseEven v z) ∧
      orbitPeriod χ 1 F v w=
        ∫z : ℍ,AffineThetaFinite.indexed χ w.val*star (F (real w • z))*baseEven v z := by
  obtain ⟨hi,he⟩ := whole_period χ F hF hd hI w v hv
  have ht := (TernaryThetaRationalSplitGaussian.measure_preserving w).integrable_comp_of_integrable hi
  have hf : (fun z : ℍ=>star (F (real w • z))*
      TernaryThetaAffineEvenGaussian.gaussian χ v w (real w • z))=
      fun z : ℍ=>AffineThetaFinite.indexed χ w.val*star (F (real w • z))*baseEven v z := by
    funext z
    rw [gaussian]
    ring
  constructor
  · change Integrable (fun z : ℍ=>star (F (real w • z))*
      TernaryThetaAffineEvenGaussian.gaussian χ v w (real w • z)) at ht
    rwa [hf] at ht
  · rw [he,←(TernaryThetaRationalSplitGaussian.measure_preserving w).integral_comp
      (measurableEmbedding_const_smul (real w))
      (fun z : ℍ=>star (F z)*TernaryThetaAffineEvenGaussian.gaussian χ v w z),hf]

lemma integrable_pairing (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>star (transfer χ F z)*baseEven v z) := by
  simp_rw [star_transfer,Finset.sum_mul]
  exact integrable_finsetSum _ (fun o _=>(translated_period χ F hF hd hI o.out v hv).1)

/-- The literal affine even coefficient uses its actual finite transfer and original covering degree. -/
lemma coefficient (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1 (TernaryThetaAffineEvenLift.lift χ F) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*
        ∫z : ℍ,star (transfer χ F z)*baseEven v z := by
  rw [TernaryThetaAffineEvenLiftCoefficient.coefficient_lift χ F hF hd 1 v hv,
    fiber_eq_orbits χ 1 F hF hd hI v hv,tsum_fintype]
  congr 1
  simp_rw [(translated_period χ F hF hd hI _ v hv).2,star_transfer,Finset.sum_mul]
  exact (integral_finsetSum Finset.univ
    (fun o _=>(translated_period χ F hF hd hI o.out v hv).1)).symm

open EffectiveNebentypus AutomorphicLaplacian
variable (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

lemma actual_integrable (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>star (ActualAffineFiniteTransfer.source χ u lam he z)*baseEven v z) :=
  integrable_pairing χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (TernaryThetaRamifiedEvenSplitPeriod.actual_invariant χ u lam he hc) v hv

lemma actual_coefficient (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1 (TernaryThetaAffineEvenLift.actual χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*
        ∫z : ℍ,star (ActualAffineFiniteTransfer.source χ u lam he z)*baseEven v z :=
  coefficient χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (TernaryThetaRamifiedEvenSplitPeriod.actual_invariant χ u lam he hc) v hv

end DirichletWeylBound.AffineEvenTransfer
