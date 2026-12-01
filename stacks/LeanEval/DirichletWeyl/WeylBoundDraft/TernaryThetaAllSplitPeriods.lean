module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFiniteSplitOrbits

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAllSplitPeriods
open Matrix UpperHalfPlane MeasureTheory Set CongruenceSubgroup
open TernaryTraceZero TernaryThetaEffectiveOrbits TernaryThetaPrincipalDomain
open TernaryThetaRamifiedOddOrbitPeriods TernaryThetaRamifiedOddCoefficient
open TernaryThetaFiniteSplitOrbits TernaryThetaRamifiedShearGeometry
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

/-- Every original norm-one vector has trivial stabilizer in the effective principal group. -/
lemma effective_stabilizer (w : Fiber (q*q) 0 1) (g : group (q*q)) (hg : g • w=w) : g=1 := by
  obtain ⟨a,rfl⟩ := projection_surjective (q*q) g
  have h := congrArg embedding hg
  rw [embedding_action] at h
  have hc : conjugate a.val (embedding w).val=(embedding w).val :=
    congrArg (fun v : IntegralSplitFiniteOrbits.UnitFiber=>v.val) h
  apply Subtype.ext
  exact (HyperbolicQuotient.effectiveProjection_eq_one_iff a.val).mpr
    (integral_split_stabilizer _ (embedding w).property a.val hc)

lemma ae_domain (w : Fiber (q*q) 0 1) : ∀ᵐ z : ℍ,z∈RelativePrincipalDomain.domain (group (q*q))
    (MulAction.stabilizer (group (q*q)) w) := by
  filter_upwards [RelativePrincipalDomain.ae_covers (group (q*q))
    (MulAction.stabilizer (group (q*q)) w)] with z hz
  obtain ⟨k,hk⟩ := hz
  have he : k.val=1 := effective_stabilizer w k.val k.property
  change k.val • z∈_ at hk
  simpa only [he,one_smul] using hk

/-- Every original split orbit period, not just the diagonal, is a full-plane integral. -/
lemma whole_period (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z) (w : Fiber (q*q) 0 1) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>star (F z)*gaussian χ v w z) ∧
      orbitPeriod χ 1 F v w=∫z : ℍ,star (F z)*gaussian χ v w z := by
  have h := (orbit_period χ 1 F hF hd hI w v hv).1
  have hm : (volume : Measure ℍ).restrict (RelativePrincipalDomain.domain (group (q*q))
      (MulAction.stabilizer (group (q*q)) w))=volume :=
    Measure.restrict_eq_self_of_ae_mem (ae_domain w)
  constructor
  · rwa [IntegrableOn,hm] at h
  · unfold orbitPeriod
    rw [hm]

/-- The entire original norm-one coefficient is one integral of the full finite orbit kernel. -/
lemma coefficient_finite_integral (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀g : group (q*q),∀z : ℍ,F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 1 (TernaryThetaRamifiedOddLift.lift χ F) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*((v^(3/2:ℝ):ℝ):ℂ)*
        ∫z : ℍ,star (F z)*∑o : Orbits (q*q) 0 1,gaussian χ v o.out z := by
  rw [coefficient_finite_orbits χ F hF hd hI v hv]
  congr 1
  simp_rw [(whole_period χ F hF hd hI _ v hv).2,Finset.mul_sum]
  exact (integral_finset_sum Finset.univ (fun o _=>(whole_period χ F hF hd hI o.out v hv).1)).symm

end DirichletWeylBound.TernaryThetaAllSplitPeriods
