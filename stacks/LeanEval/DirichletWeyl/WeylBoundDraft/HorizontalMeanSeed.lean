module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalMeanPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.ComplexPlaneLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedGradientL2
public import Mathlib.Analysis.Complex.RealDeriv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HorizontalMeanSeed
open Complex CompactPoincareSeries CompactEuclideanGreen WeightedGradientL2
open HorizontalMeanPartition ComplexPlaneLaplacian
open scoped ContDiff

/-- The concrete compact plane test used to extract horizontal means. -/
def tensor (η : ℝ → ℂ) (z : ℂ) : ℂ := (cutoff z.re : ℂ) * η z.im

theorem smooth_tensor {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (tensor η) := by
  exact (Complex.ofRealCLM.contDiff.comp (smooth_cutoff.comp Complex.reCLM.contDiff)).mul
    (hη.comp Complex.imCLM.contDiff)

theorem support_tensor {η : ℝ → ℂ} (hc : HasCompactSupport η)
    (hp : tsupport η ⊆ Set.Ioi (0:ℝ)) : SeedSupport (tensor η) := by
  let K : Set ℂ := Complex.equivRealProdCLM.toHomeomorph ⁻¹'
    (tsupport cutoff ×ˢ tsupport η)
  have hK : IsCompact K := Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (compact_cutoff.prod hc)
  have hs : Function.support (tensor η) ⊆ K := by
    intro z hz
    have hn := mul_ne_zero_iff.mp hz
    change z.re ∈ tsupport cutoff ∧ z.im ∈ tsupport η
    exact ⟨subset_tsupport cutoff (fun h => hn.1 (by simp [h])), subset_tsupport η hn.2⟩
  have ht : tsupport (tensor η) ⊆ K := closure_minimal hs hK.isClosed
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK hs, fun z hz => hp (ht hz).2⟩

def seed (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) : SmoothSeed := ⟨tensor η, support_tensor hc hp, smooth_tensor hη⟩

/-- The literal original Laplacian of the mean-extracting plane seed. -/
theorem hypLap_tensor {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (z : ℂ) (hz : 0 < z.im) :
    hypLap (tensor η) z = -(z.im : ℂ)^2 *
      (((deriv (deriv cutoff) z.re : ℝ) : ℂ) * η z.im +
        (cutoff z.re : ℂ) * deriv (deriv η) z.im) := by
  let F : Plane → ℂ := fun p => (cutoff p.1 : ℂ) * η p.2
  have hF : ContDiff ℝ 2 F := by
    apply ContDiff.of_le (n := ∞) _ (by simp)
    exact (Complex.ofRealCLM.contDiff.comp (smooth_cutoff.comp contDiff_fst)).mul
      (hη.comp contDiff_snd)
  have hbase := hypLap_planeCoord hF.contDiffOn hz
  change hypLap (tensor η) z = _ at hbase
  rw [hbase]
  have hd (x : ℝ) := (smooth_cutoff.differentiable (by simp) x).hasDerivAt.ofReal_comp
  have hdd (x : ℝ) := ((smooth_cutoff.of_le (by simp) : ContDiff ℝ 2 cutoff).differentiable_deriv_two x).hasDerivAt.ofReal_comp
  have hηd (y : ℝ) := (hη.differentiable (by simp) y).hasDerivAt
  have hηdd (y : ℝ) := ((hη.of_le (by simp) : ContDiff ℝ 2 η).differentiable_deriv_two y).hasDerivAt
  have hx : deriv (fun x => F (x,z.im)) = fun x => ((deriv cutoff x : ℝ) : ℂ) * η z.im := by
    funext x
    exact ((hd x).mul_const (η z.im)).deriv
  have hy : deriv (fun y => F (z.re,y)) = fun y => (cutoff z.re : ℂ) * deriv η y := by
    funext y
    exact ((hηd y).const_mul (cutoff z.re : ℂ)).deriv
  change -(z.im : ℂ)^2 * (deriv (deriv (fun x => F (x,z.im))) z.re +
    deriv (deriv (fun y => F (z.re,y))) z.im) = _
  rw [hx, hy, ((hdd z.re).mul_const (η z.im)).deriv,
    ((hηdd z.im).const_mul (cutoff z.re : ℂ)).deriv]

end DirichletWeylBound.HorizontalMeanSeed
