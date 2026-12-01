module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinContinuation
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinZetaRegularization
public import Mathlib.Analysis.Analytic.Uniqueness

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinRegularizedContinuation

open Complex EisensteinCoefficientUniform EisensteinNonzeroContinuation EisensteinContinuation
open EisensteinZetaRegularization
open scoped Topology

/-- The pole-removed full Eisenstein function, defined by the entire regularized zeta factor. -/
def regularizedE {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (p : ℝ × ℝ) : ℂ :=
  (s-1)*(p.2 : ℂ)^s + scatteringFactor χ s * (p.2 : ℂ)^(1-s) * shiftedZeta s +
    (s-1)*nonzeroPart χ s p

/-- Actual holomorphy across s=1, including the summation over all nonzero modes. -/
theorem analyticOnNhd_regularizedE {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℝ × ℝ} (hp : 0 < p.2) :
    AnalyticOnNhd ℂ (fun s => regularizedE χ s p) spectralDomain := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_spectralDomain
  intro s hs
  have hy : (p.2 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hone : DifferentiableAt ℂ (fun u : ℂ => u-1) s := differentiableAt_id.sub_const _
  exact (((hone.mul (differentiableAt_id.const_cpow (.inl hy))).add
    (((differentiableAt_scatteringFactor χ hs).mul
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (.inl hy))).mul
        (differentiable_shiftedZeta s))).add
          (hone.mul ((analyticOnNhd_nonzeroPart χ hp s hs).differentiableAt))).differentiableWithinAt

/-- Away from one the regularization is exactly multiplication by s-1. -/
theorem regularizedE_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ≠ 1) (p : ℝ × ℝ) : regularizedE χ s p = (s-1)*continuedE χ s p := by
  rw [regularizedE,shiftedZeta_eq hs,continuedE,constantTerm]
  ring

/-- The removable value is given by the exact residue of the scattering term. -/
theorem regularizedE_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : ℝ × ℝ) : regularizedE χ 1 p = scatteringFactor χ 1 / 2 := by
  simp [regularizedE,div_eq_mul_inv]

/-- Coordinate specialization of the continuation agrees with the actual old series. -/
theorem continuedE_eq_eisenstein_upper {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (z : UpperHalfPlane) :
    continuedE χ s (z.re,z.im) = NonholomorphicEisenstein.eisenstein χ s z := by
  have hp : PoincareFourier.point z.re z.im z.im_pos = z := by
    apply UpperHalfPlane.ext
    exact Complex.ext (by rfl) (by rfl)
  rw [continuedE_eq_eisenstein χ hs z.re z.im z.im_pos,hp]

theorem regularizedE_eq_eisenstein {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (z : UpperHalfPlane) :
    regularizedE χ s (z.re,z.im) = (s-1)*NonholomorphicEisenstein.eisenstein χ s z := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  rw [regularizedE_eq χ hs1,continuedE_eq_eisenstein_upper χ hs z]

/-- The half-plane is connected; removing the pole before applying uniqueness avoids a puncture. -/
theorem isPreconnected_spectralDomain : IsPreconnected spectralDomain :=
  (convex_halfSpace_gt Complex.reLm.isLinear (1/2 : ℝ)).isPreconnected

/-- Automorphy of the actual regularized continuation follows by holomorphic uniqueness. -/
theorem regularizedE_smul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) (g : CongruenceSubgroup.Gamma0 q) (z : UpperHalfPlane) :
    regularizedE χ s ((g.val • z).re,(g.val • z).im) =
      KloostermanCosets.nebentypus χ g * regularizedE χ s (z.re,z.im) := by
  have htwo : (2 : ℂ) ∈ spectralDomain := by norm_num [spectralDomain]
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (analyticOnNhd_regularizedE χ (p := ((g.val • z).re,(g.val • z).im)) (g.val • z).im_pos)
    (AnalyticOnNhd.mul analyticOnNhd_const
      (analyticOnNhd_regularizedE χ (p := (z.re,z.im)) z.im_pos))
    isPreconnected_spectralDomain htwo ?_ hs
  refine Filter.eventually_of_mem ?_ (fun u (hu : 1 < u.re) => ?_)
  · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : 1 < (2 : ℂ).re)
  · dsimp only
    rw [regularizedE_eq_eisenstein χ hu,regularizedE_eq_eisenstein χ hu,
      NonholomorphicEisenstein.eisenstein_smul]
    ring

/-- The genuine continued Eisenstein function has the same nebentypus transformation law. -/
theorem continuedE_smul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s ∈ continuationDomain) (g : CongruenceSubgroup.Gamma0 q) (z : UpperHalfPlane) :
    continuedE χ s ((g.val • z).re,(g.val • z).im) =
      KloostermanCosets.nebentypus χ g * continuedE χ s (z.re,z.im) := by
  have h := regularizedE_smul χ hs.1 g z
  rw [regularizedE_eq χ hs.2,regularizedE_eq χ hs.2] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr hs.2)
  calc
    _ = _ := h
    _ = _ := by ring

end DirichletWeylBound.EisensteinRegularizedContinuation
