module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HorizontalMeanSeed

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HorizontalSecondSeed
open Complex CompactPoincareSeries CompactEuclideanGreen WeightedGradientL2
open HorizontalMeanPartition
open scoped ContDiff

/-- Literal horizontal second-derivative tensor. -/
def tensor (η : ℝ → ℂ) (z : ℂ) : ℂ :=
  ((deriv (deriv cutoff) z.re : ℝ) : ℂ) * η z.im

theorem smooth_second : ContDiff ℝ ∞ (deriv (deriv cutoff)) := by
  simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
    smooth_cutoff.iterate_deriv 2

theorem smooth_tensor {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (tensor η) := by
  exact (Complex.ofRealCLM.contDiff.comp (smooth_second.comp Complex.reCLM.contDiff)).mul
    (hη.comp Complex.imCLM.contDiff)

theorem support_tensor {η : ℝ → ℂ} (hc : HasCompactSupport η)
    (hp : tsupport η ⊆ Set.Ioi (0:ℝ)) : SeedSupport (tensor η) := by
  let K : Set ℂ := Complex.equivRealProdCLM.toHomeomorph ⁻¹'
    (tsupport (deriv (deriv cutoff)) ×ˢ tsupport η)
  have hK : IsCompact K := Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (compact_cutoff.deriv.deriv.prod hc)
  have hs : Function.support (tensor η) ⊆ K := by
    intro z hz
    have hn := mul_ne_zero_iff.mp hz
    change z.re ∈ tsupport (deriv (deriv cutoff)) ∧ z.im ∈ tsupport η
    exact ⟨subset_tsupport _ (fun h => hn.1 (by simp [h])), subset_tsupport η hn.2⟩
  have ht : tsupport (tensor η) ⊆ K := closure_minimal hs hK.isClosed
  exact ⟨HasCompactSupport.of_support_subset_isCompact hK hs, fun z hz => hp (ht hz).2⟩

def seed (η : ℝ → ℂ) (hc : HasCompactSupport η) (hp : tsupport η ⊆ Set.Ioi (0:ℝ))
    (hη : ContDiff ℝ ∞ η) : SmoothSeed := ⟨tensor η, support_tensor hc hp, smooth_tensor hη⟩

/-- Differentiating a vertical test twice keeps its support compact and at positive height. -/
theorem vertical_second_support {η : ℝ → ℂ} (hc : HasCompactSupport η)
    (hp : tsupport η ⊆ Set.Ioi (0:ℝ)) :
    HasCompactSupport (deriv (deriv η)) ∧ tsupport (deriv (deriv η)) ⊆ Set.Ioi (0:ℝ) :=
  ⟨hc.deriv.deriv,tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hp)⟩

theorem vertical_second_smooth {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (deriv (deriv η)) := by
  simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using hη.iterate_deriv 2

/-- Absorb the cancelling y² factor into an actual compact vertical seed. -/
def heightSq (η : ℝ → ℂ) (y : ℝ) : ℂ := (y : ℂ)^2 * η y

theorem heightSq_support {η : ℝ → ℂ} (hc : HasCompactSupport η)
    (hp : tsupport η ⊆ Set.Ioi (0:ℝ)) :
    HasCompactSupport (heightSq η) ∧ tsupport (heightSq η) ⊆ Set.Ioi (0:ℝ) :=
  ⟨hc.mul_left, tsupport_mul_subset_right.trans hp⟩

theorem heightSq_smooth {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (heightSq η) :=
  (Complex.ofRealCLM.contDiff.pow 2).mul hη

end DirichletWeylBound.HorizontalSecondSeed
