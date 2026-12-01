module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFiberPeriods
public import LeanEval.DirichletWeyl.WeylBoundDraft.RelativePrincipalDomain

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOrbitPeriods
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaDiscriminant TernaryThetaCosetKernel TernaryThetaFrequency
open TernaryThetaKernelCoefficient TernaryThetaPrincipalDomain TernaryThetaCuspPairing
open TernaryThetaEffectiveOrbits TernaryThetaFiberPeriods TernaryThetaDomainPairing

variable (N : ℕ) [NeZero N] (r : Residues N) (n : ℤ)

lemma gaussian_action (g : group N) (w : Fiber N r n) (z : ℍ) (v : ℝ) (hv : 0 < v) :
    gaussian N r v (g • w : Fiber N r n) (g • z) = gaussian N r v w z := by
  obtain ⟨a,rfl⟩ := projection_surjective N g
  change gaussian N r v (effectiveReindex N r (projection N a) w) (a.val • z) = _
  rw [effectiveReindex_projection,gaussian_term N r v hv,gaussian_term N r v hv]
  exact TernaryThetaPrincipalInvariant.term_action a r z _ w

lemma gaussian_covariance (g : group N) (w : Fiber N r n) (z : ℍ) (v : ℝ) (hv : 0 < v) :
    gaussian N r v (g • w : Fiber N r n) z = gaussian N r v w (g⁻¹ • z) := by
  simpa using gaussian_action N r n g w (g⁻¹ • z) v hv

/-- The genuine orbit point corresponding to a coset of its effective stabilizer. -/
def cosetVector (w : Fiber N r n) : group N ⧸ MulAction.stabilizer (group N) w → Fiber N r n :=
  MulAction.ofQuotientStabilizer (group N) w

lemma cosetVector_out (w : Fiber N r n) (i : group N ⧸ MulAction.stabilizer (group N) w) :
    cosetVector N r n w i = Quotient.out i • w := by
  conv_lhs => rw [←Quotient.out_eq' i]
  exact MulAction.ofQuotientStabilizer_mk _ _ _

lemma cosetVector_injective (w : Fiber N r n) : Function.Injective (cosetVector N r n w) :=
  MulAction.injective_ofQuotientStabilizer _ _

/-- The literal period over a genuine effective stabilizer fundamental domain. -/
def orbitPeriod (F : ℍ → ℂ) (v : ℝ) (w : Fiber N r n) : ℂ :=
  ∫ z in RelativePrincipalDomain.domain (group N) (MulAction.stabilizer (group N) w),
    star (F z)*gaussian N r v w z

variable (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
  (hI : ∀ (g : group N) (z : ℍ), F (g • z)=F z)

include hI in
lemma pairing_covariance (g : group N) (w : Fiber N r n) (z : ℍ) (v : ℝ) (hv : 0 < v) :
    star (F (g⁻¹ • z))*gaussian N r v w (g⁻¹ • z) =
      star (F z)*gaussian N r v (g • w : Fiber N r n) z := by
  rw [hI,gaussian_covariance N r n g w z v hv]

include hF hd in
lemma summable_coset_norm (w : Fiber N r n) (v : ℝ) (hv : 0 < v) :
    Summable (fun i : group N ⧸ MulAction.stabilizer (group N) w =>
      ∫ z in domain N, ‖star (F z)*gaussian N r v (cosetVector N r n w i) z‖) := by
  exact (hasSum_integral_norm N F hF r hd v hv).summable.comp_injective
    (Subtype.val_injective.comp (cosetVector_injective N r n w))

include hF hd hI in
lemma orbit_period (w : Fiber N r n) (v : ℝ) (hv : 0 < v) :
    IntegrableOn (fun z => star (F z)*gaussian N r v w z)
      (RelativePrincipalDomain.domain (group N) (MulAction.stabilizer (group N) w)) ∧
    orbitPeriod N r n F v w =
      ∑' i : group N ⧸ MulAction.stabilizer (group N) w,
        vectorPeriod N F r v (cosetVector N r n w i) := by
  have he (i : group N ⧸ MulAction.stabilizer (group N) w) (z : ℍ) :
      star (F ((Quotient.out i)⁻¹ • z))*gaussian N r v w ((Quotient.out i)⁻¹ • z) =
        star (F z)*gaussian N r v (cosetVector N r n w i) z := by
    rw [cosetVector_out]
    exact pairing_covariance N r n F hI _ w z v hv
  have hh := RelativePrincipalDomain.unfold_integral (group N) (MulAction.stabilizer (group N) w)
    (fun z => star (F z)*gaussian N r v w z)
    (fun i => by simpa only [he,TernaryThetaPrincipalDomain.domain,IntegrableOn] using integrable_vector N F hF r hd v hv (cosetVector N r n w i))
    (by simpa only [he,TernaryThetaPrincipalDomain.domain] using summable_coset_norm N r n F hF hd w v hv)
  simpa only [he,orbitPeriod,vectorPeriod,TernaryThetaPrincipalDomain.domain] using hh

/-- Exact orbit-stabilizer decomposition of the original quadratic fiber. -/
def decomposition : Fiber N r n ≃ Σ o : Orbits N r n,
    group N ⧸ MulAction.stabilizer (group N) o.out :=
  MulAction.selfEquivSigmaOrbitsQuotientStabilizer (group N) (Fiber N r n)

lemma decomposition_symm (o : Orbits N r n)
    (i : group N ⧸ MulAction.stabilizer (group N) o.out) :
    (decomposition N r n).symm ⟨o,i⟩ = cosetVector N r n o.out i := by
  rfl

include hF hd hI in
lemma summable_orbitPeriod (v : ℝ) (hv : 0 < v) :
    Summable (fun o : Orbits N r n => orbitPeriod N r n F v o.out) := by
  have hs := (summable_vectorPeriod N F hF r hd v hv).comp_injective
    (Subtype.val_injective.comp (decomposition N r n).symm.injective)
  have h := hs.sigma
  simpa only [Function.comp_apply,decomposition_symm,←(orbit_period N r n F hF hd hI _ v hv).2] using h

include hF hd hI in
/-- The literal shifted Fourier coefficient, unfolded over all effective orbits,
with zero and nonzero isotropic orbits included. -/
lemma coefficient_orbits (v : ℝ) (hv : 0 < v) :
    coefficient N r n (TernaryThetaLift.lift N F r) v hv =
      (coveringDegree N:ℂ)⁻¹*(Real.sqrt v:ℂ)*
        ∑' o : Orbits N r n, orbitPeriod N r n F v o.out := by
  rw [coefficient_period N F hF r hd n v hv]
  congr 1
  have hs := (summable_vectorPeriod N F hF r hd v hv).comp_injective
    (Subtype.val_injective.comp (decomposition N r n).symm.injective)
  rw [←(decomposition N r n).symm.tsum_eq (fun w => vectorPeriod N F r v w)]
  calc
    _ = ∑' o : Orbits N r n, ∑' i : group N ⧸ MulAction.stabilizer (group N) o.out,
        vectorPeriod N F r v ((decomposition N r n).symm ⟨o,i⟩) := by
      simpa only [Function.comp_apply] using hs.tsum_sigma
    _ = _ := by
      apply tsum_congr
      intro o
      simp_rw [decomposition_symm]
      exact (orbit_period N r n F hF hd hI o.out v hv).2.symm

end DirichletWeylBound.TernaryThetaOrbitPeriods
