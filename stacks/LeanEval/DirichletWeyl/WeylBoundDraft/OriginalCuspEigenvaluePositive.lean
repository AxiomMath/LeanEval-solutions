module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspEnergyZero
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeSmoothRepresentative
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothInfinityCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassStrictSpectralOrder

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCuspEigenvaluePositive
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus AutomorphicLaplacian
open AutomorphicClosedForm
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

include he in
/-- Exact original eigenvector energy identity in real scalars. -/
theorem energy : lam*‖u.val‖^2=
    ‖closedGradient (character χ) (norm_character χ) (formLift (character χ) (norm_character χ) u)‖^2 := by
  have h := congrArg Complex.re (quadratic (character χ) (norm_character χ) u)
  rw [he,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Complex.ofReal_re] at h
  have hi : (inner ℂ u.val u.val).re=‖u.val‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) u.val
  rwa [hi] at h

include he in
/-- Nonnegative original eigenvalues follow from the genuine energy, for nonzero vectors. -/
theorem nonnegative (hu : u.val≠0) : 0≤lam := by
  have h := energy χ u lam he
  have hn : 0<‖u.val‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hg := sq_nonneg ‖closedGradient (character χ) (norm_character χ)
    (formLift (character χ) (norm_character χ) u)‖
  nlinarith

include he in
/-- No nonzero original cuspidal eigenvector has zero closed gradient. -/
theorem zero_of_gradient_zero (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (hg : closedGradient (character χ) (norm_character χ) (formLift (character χ) (norm_character χ) u)=0) :
    u.val=0 := by
  let i := FrickeSmoothRepresentative.index q
  let hs := FrickeSmoothRepresentative.singular χ
  have hz := OriginalCuspEnergyZero.coefficient_zero χ u lam he hc hg i hs
  have hf : OriginalSmoothAutomorphy.function χ u lam he i hs=0 := by
    funext z
    unfold OriginalSmoothAutomorphy.function SmoothCuspUnscale.unscale
    rw [OriginalCuspBesselSmooth.function_eq_tsum χ u lam he i hs
      (show 0<((CuspScaling.scaling q (RationalCuspAtlas.matrix i))⁻¹ • z).im from
        ((CuspScaling.scaling q (RationalCuspAtlas.matrix i))⁻¹ • z).im_pos)]
    simp only [OriginalCuspBesselSeries.profile,hz,zero_mul,tsum_zero,Pi.zero_apply]
  apply Lp.ext
  have h := (OriginalSmoothAutomorphy.ae_domain χ u lam he i hs hc).symm
  rw [hf] at h
  exact h.trans (Lp.coeFn_zero ℂ 2 _).symm

include he in
/-- Every nonzero genuine original cuspidal Laplacian eigenvector has strictly positive eigenvalue. -/
theorem positive (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (hu : u.val≠0) : 0<lam := by
  have hL := nonnegative χ u lam he hu
  by_contra hn
  have hzero : lam=0 := by linarith
  have h := energy χ u lam he
  rw [hzero,zero_mul] at h
  have hg : closedGradient (character χ) (norm_character χ)
      (formLift (character χ) (norm_character χ) u)=0 := by
    apply norm_eq_zero.mp
    have hn := norm_nonneg (closedGradient (character χ) (norm_character χ)
      (formLift (character χ) (norm_character χ) u))
    nlinarith
  exact hu (zero_of_gradient_zero χ u lam he hc hg)

include he in
/-- A nonzero original first coefficient ensures a nonzero original vector, without assuming its nonvanishing. -/
theorem positive_of_first_coefficient (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    (hρ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0) : 0<lam := by
  apply positive χ u lam he hc
  intro hu
  apply hρ
  apply OriginalHeckeCoefficients.coefficient_unique χ u lam he 1 (by norm_num) 0
  have hp : CuspidalZeroMode.representative χ u.val =ᵐ[volume] (0 : UpperHalfPlane → ℂ) := by
    rw [hu]
    exact CuspidalZeroMode.representative_zero χ
  have hm := SmoothInfinityCoefficient.ae_original χ u.val 0 continuous_const hp 1
  filter_upwards [hm] with y hy
  simpa only [SmoothInfinityCoefficient.coefficient,UnitIntervalFourier.coeff,Pi.zero_apply,
    mul_zero,integral_zero,zero_mul] using hy

include he in
/-- All nonzero original cuspidal eigenvectors have canonical order strictly inside the Gamma strip. -/
theorem order_bound (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (hu : u.val≠0) :
    |(Complex.sqrt (1/4-(lam:ℂ))).re|<1/2 :=
  MaassStrictSpectralOrder.sqrt_bound (positive χ u lam he hc hu)

end DirichletWeylBound.OriginalCuspEigenvaluePositive
