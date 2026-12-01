module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeSmoothRepresentative
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothInfinityCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCanonicalFourier
open EffectiveNebentypus AutomorphicLaplacian FrickeSmoothRepresentative
open UpperHalfPlane HyperbolicQuotient CuspNebentypus KloostermanCosets
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

include hc in
/-- The canonical original smooth representative is genuinely period one at literal infinity. -/
lemma periodic (y : ℝ) (hy : 0<y) :
    Function.Periodic (fun x : ℝ => function χ u lam he (ofComplex (⟨x,y⟩:ℂ))) 1 := by
  have ha (g : CongruenceSubgroup.Gamma0 q) (z : ℍ) :
      function χ u lam he (g • z)=nebentypus χ g*function χ u lam he z := by
    rw [←gamma0Projection_smul,automorphic χ u lam he hc,character_projection]
  have h := OriginalAllCuspZeroMode.slice_periodic χ ha (1:KloostermanCosets.SL2)
    (OriginalInfinityZeroMode.singular_one χ) hy
  intro x
  simpa only [CuspTailEnergy.slice,OriginalInfinityZeroMode.scaling_one,one_smul] using h x

include hc in
/-- Actual canonical coefficients at every signed index and every positive height, including zero. -/
lemma coefficient (n : ℤ) {y : ℝ} (hy : 0<y) :
    SmoothInfinityCoefficient.coefficient (function χ u lam he) n y=
      OriginalHeckeCoefficients.coefficient χ u lam he n *
        OriginalPoincareBessel.profile (Complex.sqrt (1/4-(lam:ℂ))) n y := by
  by_cases hn : n=0
  · subst n
    rw [OriginalHeckeCoefficients.coefficient_zero,zero_mul]
    exact SmoothInfinityCoefficient.zero_mode χ u.val hc _ (continuous χ u lam he)
      (ae_eq χ u lam he hc) hy
  · exact SmoothInfinityCoefficient.equals_profile χ u lam he _ (continuous χ u lam he)
      (ae_eq χ u lam he hc) n hn hy

end DirichletWeylBound.OriginalCanonicalFourier
