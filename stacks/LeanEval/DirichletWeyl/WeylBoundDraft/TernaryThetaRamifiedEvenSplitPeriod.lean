module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedEvenOrbitPeriods
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedSplitPeriod
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenCentralPeriod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaRamifiedEvenSplitPeriod
open UpperHalfPlane Complex MeasureTheory Set CongruenceSubgroup HyperbolicQuotient
open TernaryThetaPrincipalDomain TernaryThetaEffectiveOrbits TernaryThetaRamifiedSplitGeometry
open TernaryThetaRamifiedEvenCoefficient TernaryThetaRamifiedEvenOrbitPeriods OriginalSplitCoordinates
open TernaryThetaRamifiedSplitPeriod (rayPeriod ray_re ray_im)
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- Exact even archimedean weight of the original diagonal norm-one vector. -/
def weight (v s : ℝ) : ℝ := Real.exp (-(2*Real.pi*v)*(1+2*s^2))

lemma gaussian_diagonal (χ : DirichletCharacter ℂ q) (v : ℝ) (z : ℍ) :
    gaussian χ v (diagonal (q:=q)) z=(Real.exp (-(2*Real.pi*v)*(1+2*(z.re/z.im)^2)):ℂ) := by
  rw [gaussian,majorant_diagonal]
  have hχ : χ (((diagonal (q:=q)).val 0:ℤ):ZMod q)=1 := by simp [TernaryThetaRamifiedSplitGeometry.diagonal]
  rw [hχ,one_mul]

/-- The existing trivial effective stabilizer identifies this even orbit with a genuine full-plane integral. -/
lemma diagonal_period (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀ (g : group (q*q)) (z : ℍ),F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    Integrable (fun z : ℍ=>star (F z)*gaussian χ v (diagonal (q:=q)) z) ∧
    orbitPeriod χ 1 F v (diagonal (q:=q))=
      ∫z : ℍ,star (F z)*gaussian χ v (diagonal (q:=q)) z := by
  have h := (orbit_period χ 1 F hF hd hI (diagonal (q:=q)) v hv).1
  have hm : (volume : Measure ℍ).restrict (RelativePrincipalDomain.domain (group (q*q))
      (MulAction.stabilizer (group (q*q)) (diagonal (q:=q))))=volume :=
    Measure.restrict_eq_self_of_ae_mem (ae_diagonal_domain (q:=q))
  constructor
  · rwa [IntegrableOn,hm] at h
  · unfold orbitPeriod
    rw [hm]

lemma gaussian_ray (χ : DirichletCharacter ℂ q) (v s : ℝ) {y : ℝ} (hy : 0<y) :
    gaussian χ v (diagonal (q:=q)) (ray s y)=(weight v s:ℂ) := by
  rw [gaussian_diagonal,ray_re s hy,ray_im s hy,mul_div_cancel_right₀ s hy.ne']
  rfl

lemma inner_integral (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (v s : ℝ) :
    (∫y : ℝ in Ioi 0,OriginalSplitCoordinates.integrand
      (fun z=>star (F z)*gaussian χ v (diagonal (q:=q)) z) (s,y))=
      (weight v s:ℂ)*star (rayPeriod F s) := by
  have he : (∫y : ℝ in Ioi 0,OriginalSplitCoordinates.integrand
      (fun z=>star (F z)*gaussian χ v (diagonal (q:=q)) z) (s,y))=
      ∫y : ℝ in Ioi 0,(weight v s:ℂ)*star ((y:ℂ)⁻¹*F (ray s y)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change (y:ℂ)⁻¹*(star (F (ray s y))*gaussian χ v (diagonal (q:=q)) (ray s y))=_
    rw [gaussian_ray χ v s hy]
    have hyreal : star (y:ℂ)=(y:ℂ) := by rw [RCLike.star_def];exact Complex.conj_ofReal y
    simp only [star_mul,star_inv₀,hyreal]
    ring
  rw [he,integral_const_mul]
  change _*(∫y : ℝ in Ioi 0,conj ((y:ℂ)⁻¹*F (ray s y)))=_
  rw [integral_conj]
  rfl

/-- Actual integrability and exact even Gaussian ray transform; there is no odd 2s factor. -/
lemma orbit_eq (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : TernaryThetaDomainPairing.AllCuspDecay F)
    (hI : ∀ (g : group (q*q)) (z : ℍ),F (g • z)=F z) (v : ℝ) (hv : 0<v) :
    Integrable (fun s : ℝ=>(weight v s:ℂ)*star (rayPeriod F s)) ∧
    orbitPeriod χ 1 F v (diagonal (q:=q))=
      ∫s : ℝ,(weight v s:ℂ)*star (rayPeriod F s) := by
  let f : ℍ→ℂ := fun z=>star (F z)*gaussian χ v (diagonal (q:=q)) z
  have hi : Integrable f := (diagonal_period χ F hF hd hI v hv).1
  have hm : Measurable f := hF.star.measurable.mul (continuous_gaussian χ v hv _).measurable
  have hs := OriginalSplitCoordinates.integrable hm hi
  have hinner : (fun s : ℝ=>∫y in Ioi (0:ℝ),OriginalSplitCoordinates.integrand f (s,y))=
      fun s : ℝ=>(weight v s:ℂ)*star (rayPeriod F s) := funext (inner_integral χ F v)
  constructor
  · simpa only [hinner] using hs.integral_prod_left
  · rw [(diagonal_period χ F hF hd hI v hv).2,OriginalSplitCoordinates.integral hm hi]
    exact integral_congr_ae (ae_of_all _ (inner_integral χ F v))

lemma ray_zero (y : ℝ) : ray 0 y=ofComplex (Complex.I*(y:ℂ)) := by
  unfold ray
  congr 1
  apply Complex.ext <;> simp

lemma ray_reflection (s : ℝ) {y : ℝ} (hy : 0<y) : ray (-s) y=J • ray s y := by
  apply UpperHalfPlane.ext
  rw [coe_J_smul]
  change (ofComplex (⟨-s*y,y⟩:ℂ):ℂ)= -conj (ofComplex (⟨s*y,y⟩:ℂ):ℂ)
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z:=(⟨-s*y,y⟩:ℂ)) hy,
    UpperHalfPlane.ofComplex_apply_of_im_pos (z:=(⟨s*y,y⟩:ℂ)) hy]
  apply Complex.ext <;> simp

lemma rayPeriod_even (F : ℍ→ℂ) (hR : ∀z : ℍ,F (J • z)=F z) (s : ℝ) :
    rayPeriod F (-s)=rayPeriod F s := by
  unfold rayPeriod
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change (y:ℂ)⁻¹*F (ray (-s) y)=(y:ℂ)⁻¹*F (ray s y)
  rw [ray_reflection s hy,hR]

open EffectiveNebentypus AutomorphicLaplacian
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

lemma actual_ray_zero : rayPeriod (OriginalGaussTwist.function χ u lam he) 0=
    OriginalEvenCentralPeriod.period χ u lam he := by
  unfold rayPeriod OriginalEvenCentralPeriod.period SelfFrickeProfiles.axis
  simp_rw [ray_zero]

lemma actual_ray_even (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (hR : OriginalReflection.operator χ u.val=u.val) (hχ : χ (-1)=1) (s : ℝ) :
    rayPeriod (OriginalGaussTwist.function χ u lam he) (-s)=
      rayPeriod (OriginalGaussTwist.function χ u lam he) s := by
  apply rayPeriod_even
  intro z
  have hp := OriginalGaussTwistSymmetry.parity χ u lam he hc 1 (by simpa using hR) z
  simpa only [hχ,mul_one,one_mul] using hp

lemma actual_invariant (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (g : group (q*q)) (z : ℍ) :
    OriginalGaussTwist.function χ u lam he (g • z)=OriginalGaussTwist.function χ u lam he z := by
  obtain ⟨a,hA,hE⟩ := g.property
  have hga : a∈Gamma0 (q*q) := (Gamma_mem.mp hA).2.2.1
  have hg : g • z=a • z := by
    change g.val • z=effectiveProjection a • z
    rw [hE]
  rw [hg]
  exact ClassicalTwistCuspidal.level χ u lam he hc ⟨a,hga⟩ z

lemma actual_orbit_eq (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (v : ℝ) (hv : 0<v) :
    Integrable (fun s : ℝ=>(weight v s:ℂ)*star (rayPeriod (OriginalGaussTwist.function χ u lam he) s)) ∧
    orbitPeriod χ 1 (OriginalGaussTwist.function χ u lam he) v (diagonal (q:=q))=
      ∫s : ℝ,(weight v s:ℂ)*star (rayPeriod (OriginalGaussTwist.function χ u lam he) s) :=
  orbit_eq χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) (actual_invariant χ u lam he hc) v hv

lemma actual_coefficient_orbits (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (n : ℤ) (v : ℝ) (hv : 0<v) :
    TernaryThetaKernelCoefficient.coefficient (q*q) 0 n (TernaryThetaRamifiedEvenLift.actual χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*∑'o : Orbits (q*q) 0 n,
        orbitPeriod χ n (OriginalGaussTwist.function χ u lam he) v o.out :=
  coefficient_orbits χ n _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) (actual_invariant χ u lam he hc) v hv

lemma basis_ray_even (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι)
    (hk : B.parity k=1) (hχ : χ (-1)=1) (s : ℝ) :
    rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) (-s)=
      rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) s := by
  apply actual_ray_even χ (B.vector k) (B.lam k) (B.he k) (B.e k).property _ hχ s
  simpa only [OriginalCubicSpectralBasis.Basis.vector,hk,Complex.ofReal_one,one_smul] using B.reflection k

end DirichletWeylBound.TernaryThetaRamifiedEvenSplitPeriod
