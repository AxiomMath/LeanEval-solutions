module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalSecondSeed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspFourierTensor
open Complex CompactPoincareSeries CompactEuclideanGreen WeightedGradientL2
open ComplexPlaneLaplacian
open scoped ContDiff

/-- General compact smooth complex tensor for actual Fourier tests. -/
def tensor (a η : ℝ → ℂ) (z : ℂ) : ℂ := a z.re * η z.im

theorem smooth_tensor {a η : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (tensor a η) :=
  (ha.comp Complex.reCLM.contDiff).mul (hη.comp Complex.imCLM.contDiff)

theorem support_tensor {a η : ℝ → ℂ} (hca : HasCompactSupport a)
    (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ)) :
    SeedSupport (tensor a η) := by
  let K : Set ℂ := Complex.equivRealProdCLM.toHomeomorph ⁻¹' (tsupport a ×ˢ tsupport η)
  have hK : IsCompact K := Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (hca.prod hc)
  have hs : Function.support (tensor a η) ⊆ K := by
    intro z hz
    exact ⟨subset_tsupport a (mul_ne_zero_iff.mp hz).1,
      subset_tsupport η (mul_ne_zero_iff.mp hz).2⟩
  have ht : tsupport (tensor a η) ⊆ K := closure_minimal hs hK.isClosed
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK hs, fun z hz => hp (ht hz).2⟩

def seed (a η : ℝ → ℂ) (hca : HasCompactSupport a) (hc : HasCompactSupport η)
    (hp : tsupport η ⊆ Set.Ioi (0:ℝ)) (ha : ContDiff ℝ ∞ a) (hη : ContDiff ℝ ∞ η) :
    SmoothSeed := ⟨tensor a η, support_tensor hca hc hp, smooth_tensor ha hη⟩

/-- The original differential operator acts on the literal complex tensor. -/
theorem hypLap_tensor {a η : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hη : ContDiff ℝ ∞ η)
    (z : ℂ) (hz : 0 < z.im) :
    hypLap (tensor a η) z = -(z.im : ℂ)^2 *
      (deriv (deriv a) z.re * η z.im + a z.re * deriv (deriv η) z.im) := by
  let F : Plane → ℂ := fun p => a p.1 * η p.2
  have hF : ContDiff ℝ 2 F :=
    ((ha.comp contDiff_fst).mul (hη.comp contDiff_snd)).of_le (by simp)
  have hbase := hypLap_planeCoord hF.contDiffOn hz
  change hypLap (tensor a η) z = _ at hbase
  rw [hbase]
  have hd (x : ℝ) := (ha.differentiable (by simp) x).hasDerivAt
  have hdd (x : ℝ) := ((ha.of_le (by simp) : ContDiff ℝ 2 a).differentiable_deriv_two x).hasDerivAt
  have hηd (y : ℝ) := (hη.differentiable (by simp) y).hasDerivAt
  have hηdd (y : ℝ) := ((hη.of_le (by simp) : ContDiff ℝ 2 η).differentiable_deriv_two y).hasDerivAt
  have hx : deriv (fun x => F (x,z.im)) = fun x => deriv a x * η z.im := by
    funext x
    exact ((hd x).mul_const (η z.im)).deriv
  have hy : deriv (fun y => F (z.re,y)) = fun y => a z.re * deriv η y := by
    funext y
    exact ((hηd y).const_mul (a z.re)).deriv
  change -(z.im : ℂ)^2 * (deriv (deriv (fun x => F (x,z.im))) z.re +
    deriv (deriv (fun y => F (z.re,y))) z.im) = _
  rw [hx, hy, ((hdd z.re).mul_const (η z.im)).deriv,
    ((hηdd z.im).const_mul (a z.re)).deriv]

end DirichletWeylBound.CuspFourierTensor
