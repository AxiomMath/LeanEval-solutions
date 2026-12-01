module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaFiniteRationalTransfer
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedEvenSplitPeriod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EvenFiniteRationalTransfer
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaEffectiveOrbits TernaryThetaPrincipalDomain
open TernaryThetaRationalSplitConjugacy TernaryThetaFiniteRationalTransfer
open TernaryThetaRamifiedEvenOrbitPeriods
variable {q : ℕ} [NeZero q]

/-- The genuine even diagonal Gaussian, without a finite arithmetic coefficient. -/
def baseEven (v : ℝ) (z : ℍ) : ℂ :=
  (Real.exp (-(2*Real.pi*v)*(1+2*(z.re/z.im)^2)):ℂ)

lemma gaussian (χ : DirichletCharacter ℂ q) (v : ℝ) (w : Fiber (q*q) 0 1) (z : ℍ) :
    TernaryThetaRamifiedEvenCoefficient.gaussian χ v w (real w • z)=
      χ (w.val 0:ZMod q)*baseEven v z := by
  rw [TernaryThetaRamifiedEvenCoefficient.gaussian,TernaryThetaRationalSplitGaussian.majorant]
  rfl

/-- Every actual even norm-one orbit also has trivial effective stabilizer. -/
lemma whole_period (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z) (w : Fiber (q*q) 0 1) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>star (F z)*TernaryThetaRamifiedEvenCoefficient.gaussian χ v w z) ∧
      orbitPeriod χ 1 F v w=∫z : ℍ,star (F z)*TernaryThetaRamifiedEvenCoefficient.gaussian χ v w z := by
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
    Integrable (fun z : ℍ=>χ (w.val 0:ZMod q)*star (F (real w • z))*baseEven v z) ∧
      orbitPeriod χ 1 F v w=
        ∫z : ℍ,χ (w.val 0:ZMod q)*star (F (real w • z))*baseEven v z := by
  obtain ⟨hi,he⟩ := whole_period χ F hF hd hI w v hv
  have ht := (TernaryThetaRationalSplitGaussian.measure_preserving w).integrable_comp_of_integrable hi
  have hf : (fun z : ℍ=>star (F (real w • z))*
      TernaryThetaRamifiedEvenCoefficient.gaussian χ v w (real w • z))=
      fun z : ℍ=>χ (w.val 0:ZMod q)*star (F (real w • z))*baseEven v z := by
    funext z
    rw [gaussian]
    ring
  constructor
  · change Integrable (fun z : ℍ=>star (F (real w • z))*
      TernaryThetaRamifiedEvenCoefficient.gaussian χ v w (real w • z)) at ht
    rwa [hf] at ht
  · rw [he,←(TernaryThetaRationalSplitGaussian.measure_preserving w).integral_comp
      (measurableEmbedding_const_smul (real w))
      (fun z : ℍ=>star (F z)*TernaryThetaRamifiedEvenCoefficient.gaussian χ v w z),hf]

lemma integrable_pairing (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>star (transfer χ F z)*baseEven v z) := by
  simp_rw [star_transfer,Finset.sum_mul]
  exact integrable_finsetSum _ (fun o _=>(translated_period χ F hF hd hI o.out v hv).1)

/-- The COMPLETE original even coefficient uses the same finite rational-transfer source
as the odd coefficient, retaining both integral split classes and every character weight. -/
lemma coefficient (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1 (TernaryThetaRamifiedEvenLift.lift χ F) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*
        ∫z : ℍ,star (transfer χ F z)*baseEven v z := by
  rw [coefficient_orbits χ 1 F hF hd hI v hv,tsum_fintype]
  congr 1
  simp_rw [(translated_period χ F hF hd hI _ v hv).2,star_transfer,Finset.sum_mul]
  exact (integral_finsetSum Finset.univ
    (fun o _=>(translated_period χ F hF hd hI o.out v hv).1)).symm

open EffectiveNebentypus AutomorphicLaplacian
variable (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

lemma actual_integrable (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>star (ActualThetaFiniteRationalTransfer.source χ u lam he z)*baseEven v z) :=
  integrable_pairing χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (TernaryThetaRamifiedEvenSplitPeriod.actual_invariant χ u lam he hc) v hv

lemma actual_coefficient (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1 (TernaryThetaRamifiedEvenLift.actual χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*
        ∫z : ℍ,star (ActualThetaFiniteRationalTransfer.source χ u lam he z)*baseEven v z :=
  coefficient χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (TernaryThetaRamifiedEvenSplitPeriod.actual_invariant χ u lam he hc) v hv

end DirichletWeylBound.EvenFiniteRationalTransfer
