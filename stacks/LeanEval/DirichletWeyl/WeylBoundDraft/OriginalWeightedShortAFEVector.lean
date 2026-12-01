module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalProfileCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortCanonical
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortSchwartz

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalWeightedShortAFEVector
open Complex MeasureTheory Set OriginalCubicSpectralBasis UniversalKernelCubicBound
open scoped ComplexConjugate
variable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x)

/-- The actual NEWshort weighted inverse on the original logarithmic scale. -/
def profile : SchwartzMap ℝ ℂ :=
  AFEWeightedShortSchwartz.scaledProfile (2*Real.pi) T Δ hΔ hT χ j hj x hx

lemma seed_eq : OriginalKLAFEWeightedShort.seed T Δ χ j x=LogSchwartzSeed.seed (profile T Δ hΔ hT χ j hj x hx) :=
  AFEWeightedShortSchwartz.original_seed χ j hj x hx hΔ hT

/-- The genuine character-twisted Poincare vector, for each individual AFE argument. -/
def vector (n : ℕ) (hn : 0<n) : CompactQuotientL2.DomainL2 q :=
  OriginalProfileCoefficients.vector χ n hn (profile T Δ hΔ hT χ j hj x hx)
    (profile T Δ hΔ hT χ j hj x hx).continuous

lemma energy : IntegrableOn (fun y:ℝ =>
    ‖LogSchwartzSeed.seed (profile T Δ hΔ hT χ j hj x hx) y‖^2/y^2) (Ioi 0) := by
  rw [←seed_eq]
  exact (AFEWeightedShortCanonical.original_isometry T Δ hΔ hT χ j hj x hx).1

lemma moment : Integrable (momentDensity (profile T Δ hΔ hT χ j hj x hx)) := by
  change Integrable (fun r : ℝ => Real.exp (-r)*‖profile T Δ hΔ hT χ j hj x hx r‖)
  simpa only [profile,AFEWeightedShortSchwartz.original_profile χ j hj x hx hΔ hT] using
    OriginalKLAFEWeightedShort.profile_moment χ j hj x hx hΔ hT

lemma global_bound : ∃C : ℝ,0≤C ∧ ∀r : ℝ,‖profile T Δ hΔ hT χ j hj x hx r‖≤C*Real.exp r := by
  simpa only [profile,AFEWeightedShortSchwartz.original_profile χ j hj x hx hΔ hT] using
    OriginalKLAFEWeightedShort.profile_envelope χ j hj x hx hΔ hT

include hΔ hT hj hx
lemma integrable_order (ν : ℂ) (hν : |ν.re|<1) :
    IntegrableOn (fun y => OriginalKLAFEWeightedShort.seed T Δ χ j x y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile ν 1 y)) (Ioi 0) := by
  have hz : |(-I*ν).im|<1 := by
    simpa only [mul_im,neg_re,neg_im,I_re,I_im,neg_zero,zero_mul,neg_mul,one_mul,zero_add,abs_neg] using hν
  have H := OriginalKLAFEWeightedShort.integrable_transform χ j hj x hx hΔ hT hz
  have he : I*(-I*ν)=ν := by simp [←mul_assoc]
  simpa only [he] using H

lemma integrable_canonical {lam : ℝ} (hlam : 0≤lam) :
    IntegrableOn (fun y => OriginalKLAFEWeightedShort.seed T Δ χ j x y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (Complex.sqrt (1/4-(lam:ℂ))) 1 y)) (Ioi 0) :=
  integrable_order T Δ hΔ hT χ j hj x hx _ ((MaassSpectralOrderBound.sqrt_bound hlam).trans_lt (by norm_num))

lemma integrable_real (t : ℝ) :
    IntegrableOn (fun y => OriginalKLAFEWeightedShort.seed T Δ χ j x y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (I*(t:ℂ)) 1 y)) (Ioi 0) :=
  integrable_order T Δ hΔ hT χ j hj x hx _ (by simp)

variable [NeZero q]

lemma cusp_coefficient (n : ℕ) (hn : 0<n) (B : Basis χ) (k : B.ι) :
    OriginalPoincareParseval.coefficient χ B.e (vector T Δ hΔ hT χ j hj x hx n hn) k=
      conj (OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1)*
        OriginalPoincareBessel.transform (Complex.sqrt (1/4-(B.lam k:ℂ))) 1 (OriginalKLAFEWeightedShort.seed T Δ χ j x)*
        OriginalHeckeNormalization.coefficient χ (B.vector k) (B.lam k) (B.he k) n := by
  obtain ⟨C,hC,hb⟩ := global_bound T Δ hΔ hT χ j hj x hx
  have hi := integrable_canonical T Δ hΔ hT χ j hj x hx (B.positive k).le
  rw [seed_eq T Δ hΔ hT χ j hj x hx] at hi
  have H := OriginalProfileCoefficients.cusp_coefficient
    (profile T Δ hΔ hT χ j hj x hx) (profile T Δ hΔ hT χ j hj x hx).continuous
    (moment T Δ hΔ hT χ j hj x hx) hC hb (energy T Δ hΔ hT χ j hj x hx) χ n hn B k hi
  simpa only [←seed_eq T Δ hΔ hT χ j hj x hx,vector] using H

/-- The selected coefficient retains the original minus-t orientation and nonquadratic restriction. -/
lemma standard_ae (n : ℕ) (hn : 0<n) (hχ : χ^2≠1) :
    OriginalFrickeChannel.standardTransform χ hχ (vector T Δ hΔ hT χ j hj x hx n hn) =ᵐ[volume]
      fun t => conj (FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t))*
        (conj (EisensteinHecke.coefficient q χ (-t) n)*
          OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (OriginalKLAFEWeightedShort.seed T Δ χ j x)) := by
  obtain ⟨C,hC,hb⟩ := global_bound T Δ hΔ hT χ j hj x hx
  have hi (t:ℝ) := integrable_real T Δ hΔ hT χ j hj x hx t
  simp only [seed_eq T Δ hΔ hT χ j hj x hx] at hi
  have H := OriginalProfileCoefficients.standard_ae
    (profile T Δ hΔ hT χ j hj x hx) (profile T Δ hΔ hT χ j hj x hx).continuous
    (moment T Δ hΔ hT χ j hj x hx) hC hb (energy T Δ hΔ hT χ j hj x hx) χ n hn hχ hi
  simpa only [←seed_eq T Δ hΔ hT χ j hj x hx,vector] using H

end DirichletWeylBound.OriginalWeightedShortAFEVector
