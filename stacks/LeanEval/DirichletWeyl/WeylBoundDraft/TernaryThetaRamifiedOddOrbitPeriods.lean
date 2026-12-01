module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddFiberPeriods
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOrbitPeriods

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedOddOrbitPeriods
open UpperHalfPlane Complex MeasureTheory Set CongruenceSubgroup
open TernaryThetaRamifiedOddCoefficient TernaryThetaRamifiedOddFiberPeriods
open TernaryThetaRamifiedOddBounds TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits
open TernaryThetaKernelCoefficient (horizontal coefficient)
open TernaryThetaDomainPairing (AllCuspDecay)
open TernaryThetaOrbitPeriods (cosetVector cosetVector_out cosetVector_injective decomposition decomposition_symm)

variable {q : ℕ} [NeZero q]

lemma parameter_reindex (g : Gamma (q*q)) (w : Fin 3→ℤ) :
    TernaryThetaLattice.parameter (q*q) (TernaryThetaPrincipalInvariant.reindex g 0 w)=
      TernaryThetaLattice.action (TernaryThetaDualAction.principal g) (TernaryThetaLattice.parameter (q*q) w) := by
  have hh := TernaryThetaPrincipalInvariant.point_action g 0 w
  rw [TernaryThetaCosetRegularity.point_zero,TernaryThetaCosetRegularity.point_zero,
    ←TernaryThetaInvariant.real_conjugate] at hh
  apply Subtype.ext
  funext i
  have hi := congrFun hh i
  simp only [TernaryGaussianLattice.real] at hi
  exact_mod_cast hi

variable (χ : DirichletCharacter ℂ q) (n : ℤ)

lemma gaussian_action (g : group (q*q)) (w : Fiber (q*q) 0 n) (z : ℍ) (v : ℝ) (hv : 0<v) :
    gaussian χ v (g • w : Fiber (q*q) 0 n) (g • z)=gaussian χ v w z := by
  obtain ⟨a,rfl⟩ := projection_surjective (q*q) g
  change gaussian χ v (effectiveReindex (q*q) 0 (projection (q*q) a) w) (a.val • z)=_
  rw [effectiveReindex_projection,gaussian_term χ v hv,gaussian_term χ v hv,
    indexedTerm,indexedTerm,parameter_reindex]
  exact TernaryThetaRamifiedOddFinite.term_action χ (TernaryThetaDualAction.principal a) z _ _

lemma gaussian_covariance (g : group (q*q)) (w : Fiber (q*q) 0 n) (z : ℍ) (v : ℝ) (hv : 0 < v) :
    gaussian χ v (g • w : Fiber (q*q) 0 n) z = gaussian χ v w (g⁻¹ • z) := by
  simpa using gaussian_action χ n g w (g⁻¹ • z) v hv

/-- The literal period over a genuine effective stabilizer fundamental domain. -/
def orbitPeriod (F : ℍ → ℂ) (v : ℝ) (w : Fiber (q*q) 0 n) : ℂ :=
  ∫ z in RelativePrincipalDomain.domain (group (q*q)) (MulAction.stabilizer (group (q*q)) w),
    star (F z)*gaussian χ v w z

variable (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F)
  (hI : ∀ (g : group (q*q)) (z : ℍ), F (g • z)=F z)

include hI in
lemma pairing_covariance (g : group (q*q)) (w : Fiber (q*q) 0 n) (z : ℍ) (v : ℝ) (hv : 0 < v) :
    star (F (g⁻¹ • z))*gaussian χ v w (g⁻¹ • z) =
      star (F z)*gaussian χ v (g • w : Fiber (q*q) 0 n) z := by
  rw [hI,gaussian_covariance χ n g w z v hv]

include hF hd in
lemma summable_coset_norm (w : Fiber (q*q) 0 n) (v : ℝ) (hv : 0 < v) :
    Summable (fun i : group (q*q) ⧸ MulAction.stabilizer (group (q*q)) w =>
      ∫ z in domain (q*q), ‖star (F z)*gaussian χ v (cosetVector (q*q) 0 n w i) z‖) := by
  exact (summable_integral_norm χ F hF hd v hv).comp_injective
    (Subtype.val_injective.comp (cosetVector_injective (q*q) 0 n w))

include hF hd hI in
lemma orbit_period (w : Fiber (q*q) 0 n) (v : ℝ) (hv : 0 < v) :
    IntegrableOn (fun z => star (F z)*gaussian χ v w z)
      (RelativePrincipalDomain.domain (group (q*q)) (MulAction.stabilizer (group (q*q)) w)) ∧
    orbitPeriod χ n F v w =
      ∑' i : group (q*q) ⧸ MulAction.stabilizer (group (q*q)) w,
        vectorPeriod χ F v (cosetVector (q*q) 0 n w i) := by
  have he (i : group (q*q) ⧸ MulAction.stabilizer (group (q*q)) w) (z : ℍ) :
      star (F ((Quotient.out i)⁻¹ • z))*gaussian χ v w ((Quotient.out i)⁻¹ • z) =
        star (F z)*gaussian χ v (cosetVector (q*q) 0 n w i) z := by
    rw [cosetVector_out]
    exact pairing_covariance χ n F hI _ w z v hv
  have hh := RelativePrincipalDomain.unfold_integral (group (q*q)) (MulAction.stabilizer (group (q*q)) w)
    (fun z => star (F z)*gaussian χ v w z)
    (fun i => by simpa only [he,TernaryThetaPrincipalDomain.domain,IntegrableOn] using integrable_vector χ F hF hd v hv (cosetVector (q*q) 0 n w i))
    (by simpa only [he,TernaryThetaPrincipalDomain.domain] using summable_coset_norm χ n F hF hd w v hv)
  simpa only [he,orbitPeriod,vectorPeriod,TernaryThetaPrincipalDomain.domain] using hh

include hF hd hI in
lemma summable_orbitPeriod (v : ℝ) (hv : 0 < v) :
    Summable (fun o : Orbits (q*q) 0 n => orbitPeriod χ n F v o.out) := by
  have hs := (summable_vectorPeriod χ F hF hd v hv).comp_injective
    (Subtype.val_injective.comp (decomposition (q*q) 0 n).symm.injective)
  have h := hs.sigma
  simpa only [Function.comp_apply,decomposition_symm,←(orbit_period χ n F hF hd hI _ v hv).2] using h

include hF hd hI in
/-- The literal shifted Fourier coefficient, unfolded over all effective orbits,
with zero and nonzero isotropic orbits included. -/
lemma coefficient_orbits (v : ℝ) (hv : 0 < v) :
    coefficient (q*q) 0 n (TernaryThetaRamifiedOddLift.lift χ F) v hv =
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*
        ∑' o : Orbits (q*q) 0 n, orbitPeriod χ n F v o.out := by
  rw [coefficient_period χ F hF hd n v hv]
  congr 1
  have hs := (summable_vectorPeriod χ F hF hd v hv).comp_injective
    (Subtype.val_injective.comp (decomposition (q*q) 0 n).symm.injective)
  rw [←(decomposition (q*q) 0 n).symm.tsum_eq (fun w => vectorPeriod χ F v w)]
  calc
    _ = ∑' o : Orbits (q*q) 0 n, ∑' i : group (q*q) ⧸ MulAction.stabilizer (group (q*q)) o.out,
        vectorPeriod χ F v ((decomposition (q*q) 0 n).symm ⟨o,i⟩) := by
      simpa only [Function.comp_apply] using hs.tsum_sigma
    _ = _ := by
      apply tsum_congr
      intro o
      simp_rw [decomposition_symm]
      exact (orbit_period χ n F hF hd hI o.out v hv).2.symm

end DirichletWeylBound.TernaryThetaRamifiedOddOrbitPeriods
