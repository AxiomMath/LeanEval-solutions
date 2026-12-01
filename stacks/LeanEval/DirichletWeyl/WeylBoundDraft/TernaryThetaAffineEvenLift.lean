module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenMajorant
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenSymmetry
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualClassicalThetaLift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineEvenLift
open UpperHalfPlane Complex MeasureTheory Set Filter CongruenceSubgroup HyperbolicQuotient
open TernaryThetaPrincipalDomain TernaryThetaAffineEvenFinite
open TernaryThetaAffineEvenSymmetry TernaryThetaAffineEvenMajorant
open TernaryThetaRamifiedEvenMajorant (height continuous_height)
open TernaryThetaDomainPairing (AllCuspDecay)
open TernaryThetaCosetTranslation (translate)
variable {q : ℕ}

/-- Literal original-character even Gaussian pairing, antilinear in the supplied source. -/
def pairing (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z τ : ℍ) : ℂ :=
  star (F z)*normalized χ z τ

lemma continuous_pairing [NeZero q] (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F) :
    Continuous (fun p : ℍ×ℍ=>pairing χ F p.1 p.2) :=
  (hF.comp continuous_fst).star.mul (continuous_normalized χ)

/-- Reuse the existing positive zero-coset pairing at the SAME target height. -/
lemma norm_pairing_le [NeZero q] (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z τ : ℍ) :
    ‖pairing χ F z τ‖≤‖TernaryThetaCuspPairing.pairing (q*q) F 0 z (height τ)‖ := by
  simp only [pairing,TernaryThetaCuspPairing.pairing,norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_left (normalized_le χ z τ) (norm_nonneg _)

/-- Existing actual cusp-decay bounds transfer by the positive majorant, without a new decay proof. -/
lemma domain_bound [NeZero q] (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) {K : Set ℍ} (hK : IsCompact K) :
    ∃B : ℝ,0≤B ∧ ∀z∈domain (q*q),∀τ∈K,‖pairing χ F z τ‖≤B := by
  obtain ⟨B,hB,h⟩ := TernaryThetaDomainPairing.domain_bound (q*q) F hF 0 hd
    (hK.image continuous_height)
  exact ⟨B,hB,fun z hz τ hτ=>(norm_pairing_le χ F z τ).trans (h z hz (height τ) ⟨τ,hτ,rfl⟩)⟩

lemma integrable_pairing [NeZero q] (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) (τ : ℍ) :
    Integrable (fun z=>pairing χ F z τ) (volume.restrict (domain (q*q))) := by
  obtain ⟨B,hB,hbound⟩ := domain_bound χ F hF hd (isCompact_singleton (x:=τ))
  have hcont : Continuous (fun z=>pairing χ F z τ) :=
    (continuous_pairing χ F hF).comp (continuous_id.prodMk continuous_const)
  apply (integrableOn_const (volume_lt_top (q*q)).ne (C:=B)).mono' hcont.aestronglyMeasurable
  exact (ae_restrict_mem (measurableSet_domain (q*q))).mono
    (fun z hz=>hbound z hz τ (mem_singleton τ))

def integral (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (τ : ℍ) : ℂ :=
  ∫z in domain (q*q),pairing χ F z τ

lemma continuous_integral [NeZero q] (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) : Continuous (integral χ F) := by
  rw [continuous_iff_continuousAt]
  intro τ
  obtain ⟨K,hK,hKτ⟩ := exists_compact_mem_nhds τ
  obtain ⟨B,hB,hbound⟩ := domain_bound χ F hF hd hK
  apply continuousAt_of_dominated (bound:=fun _ : ℍ=>B)
  · exact Filter.Eventually.of_forall (fun t=>
      ((continuous_pairing χ F hF).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  · filter_upwards [hKτ] with t ht
    exact (ae_restrict_mem (measurableSet_domain (q*q))).mono (fun z hz=>hbound z hz t ht)
  · exact integrableOn_const (volume_lt_top (q*q)).ne
  · exact Filter.Eventually.of_forall (fun z=>
      ((continuous_pairing χ F hF).comp (continuous_const.prodMk continuous_id)).continuousAt)

/-- Reciprocal ORIGINAL principal covering degree and literal sqrt(v) even Gaussian integral. -/
def lift (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (τ : ℍ) : ℂ :=
  (coveringDegree (q*q):ℂ)⁻¹*integral χ F τ

lemma continuous_lift [NeZero q] (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) : Continuous (lift χ F) :=
  continuous_const.mul (continuous_integral χ F hF hd)

lemma pairing_translate (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (z τ : ℍ) :
    pairing χ F z (translate τ)=pairing χ F z τ := by rw [pairing,normalized_translate,pairing]

lemma lift_translate (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (τ : ℍ) :
    lift χ F (translate τ)=lift χ F τ := by
  unfold lift integral
  simp_rw [pairing_translate]

lemma pairing_invariant (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ)
    (ha : ∀g : Gamma0 (q*q),∀z : ℍ,F (g.val • z)=F z) (τ : ℍ)
    (g : group (q*q)) (z : ℍ) : pairing χ F (g • z) τ=pairing χ F z τ := by
  obtain ⟨a,hA,hE⟩ := g.property
  have hga : a∈Gamma0 (q*q) := (Gamma_mem.mp hA).2.2.1
  have hg : g • z=a • z := by
    change g.val • z=effectiveProjection a • z
    rw [hE]
  rw [hg,pairing,pairing,normalized_invariant χ ⟨a,hga⟩,ha ⟨a,hga⟩]

lemma integral_domain_independent (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ)
    (ha : ∀g : Gamma0 (q*q),∀z : ℍ,F (g.val • z)=F z) (τ : ℍ)
    {D : Set ℍ} (hD : IsFundamentalDomain (group (q*q)) D volume) :
    integral χ F τ=∫z in D,pairing χ F z τ :=
  (fundamental (q*q)).setIntegral_eq hD (pairing_invariant χ F ha τ)

lemma integrable_domain [NeZero q] (χ : DirichletCharacter ℂ q) (F : ℍ→ℂ) (hF : Continuous F)
    (ha : ∀g : Gamma0 (q*q),∀z : ℍ,F (g.val • z)=F z) (hd : AllCuspDecay F)
    (τ : ℍ) {D : Set ℍ} (hD : IsFundamentalDomain (group (q*q)) D volume) :
    Integrable (fun z=>pairing χ F z τ) (volume.restrict D) :=
  (hD.integrableOn_iff (fundamental (q*q)) (pairing_invariant χ F ha τ)).mpr
    (integrable_pairing χ F hF hd τ)

open EffectiveNebentypus AutomorphicLaplacian
variable [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Literal original Gauss-twist source, with no assumption that its lift is nonzero. -/
def actual (τ : ℍ) : ℂ := lift χ (OriginalGaussTwist.function χ u lam he) τ

lemma actual_absolute_convergence (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (τ : ℍ) :
    Integrable (fun z=>‖star (OriginalGaussTwist.function χ u lam he z)*normalized χ z τ‖)
      (volume.restrict (domain (q*q))) :=
  (integrable_pairing χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) τ).norm

lemma actual_continuous (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    Continuous (actual χ u lam he) :=
  continuous_lift χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)

lemma actual_translation (τ : ℍ) : actual χ u lam he (translate τ)=actual χ u lam he τ :=
  lift_translate χ _ τ

lemma actual_domain_independent (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (τ : ℍ)
    {D : Set ℍ} (hD : IsFundamentalDomain (group (q*q)) D volume) :
    actual χ u lam he τ=(coveringDegree (q*q):ℂ)⁻¹*
      ∫z in D,star (OriginalGaussTwist.function χ u lam he z)*normalized χ z τ := by
  unfold actual lift
  rw [integral_domain_independent χ _ (ClassicalTwistCuspidal.level χ u lam he hc) τ hD]
  rfl

lemma actual_absolute_convergence_domain (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (τ : ℍ)
    {D : Set ℍ} (hD : IsFundamentalDomain (group (q*q)) D volume) :
    Integrable (fun z=>‖star (OriginalGaussTwist.function χ u lam he z)*normalized χ z τ‖)
      (volume.restrict D) :=
  (integrable_domain χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ClassicalTwistCuspidal.level χ u lam he hc)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) τ hD).norm

end DirichletWeylBound.TernaryThetaAffineEvenLift
