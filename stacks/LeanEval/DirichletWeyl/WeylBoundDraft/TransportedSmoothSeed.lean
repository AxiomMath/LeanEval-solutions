module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspLaplacianCovariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedGradientL2
public import Mathlib.MeasureTheory.Group.Integral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TransportedSmoothSeed
open Complex UpperHalfPlane CompactEuclideanGreen CompactQuotientGreen
open CompactPoincareSeries WeightedGradientL2 MeasureTheory
open scoped Topology ContDiff Pointwise

/-- The actual pullback on the open upper half-plane, extended by zero elsewhere. -/
def pull (g : GL (Fin 2) ℝ) (φ : SmoothSeed) : ℂ → ℂ :=
  upper.indicator (fun z => φ.val (g • ofComplex z : ℍ))

@[simp] theorem pull_coe (g : GL (Fin 2) ℝ) (φ : SmoothSeed) (z : ℍ) :
    pull g φ z = φ.val (g • z : ℍ) := by
  change upper.indicator _ (z : ℂ) = _
  rw [Set.indicator_of_mem (show (z : ℂ) ∈ upper from z.im_pos)]
  simp

/-- Compact support is transported inside H by the genuine action homeomorphism. -/
theorem support_pull (g : GL (Fin 2) ℝ) (φ : SmoothSeed) : SeedSupport (pull g φ) := by
  let K : Set ℍ := UpperHalfPlane.coe ⁻¹' tsupport φ.val
  have hK : IsCompact K := compact_target φ.property.1
  let L : Set ℍ := (Homeomorph.smul g).symm '' K
  have hL : IsCompact L := hK.image (Homeomorph.smul g).symm.continuous
  have hLc : IsCompact (UpperHalfPlane.coe '' L) := hL.image continuous_coe
  have hs : Function.support (pull g φ) ⊆ UpperHalfPlane.coe '' L := by
    intro z hz
    have hzpos : z ∈ upper := by
      by_contra hn
      exact hz (Set.indicator_of_notMem hn _)
    change pull g φ z ≠ 0 at hz
    have hφ : φ.val (g • (⟨z,hzpos⟩ : ℍ) : ℍ) ≠ 0 := by
      change pull g φ (⟨z,hzpos⟩ : ℍ) ≠ 0 at hz
      rw [pull_coe] at hz
      exact hz
    refine ⟨⟨z,hzpos⟩, ?_, rfl⟩
    refine ⟨g • (⟨z,hzpos⟩ : ℍ), subset_tsupport φ.val hφ, ?_⟩
    exact (Homeomorph.smul g).symm_apply_apply _
  have ht : tsupport (pull g φ) ⊆ UpperHalfPlane.coe '' L :=
    closure_minimal hs hLc.isClosed
  refine ⟨HasCompactSupport.of_support_subset_isCompact hLc hs, ?_⟩
  rintro z hz
  obtain ⟨w,_,rfl⟩ := ht hz
  exact w.im_pos

/-- Smoothness is proved at the upper-half-plane points and by local vanishing off its support. -/
theorem smooth_pull (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (φ : SmoothSeed) :
    ContDiff ℝ ∞ (pull g φ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ upper
  · have he : pull g φ =ᶠ[𝓝 z] (fun w => φ.val (g • ofComplex w : ℍ)) := by
      filter_upwards [upper_open.mem_nhds hz] with w hw
      exact Set.indicator_of_mem hw _
    apply ContDiffAt.congr_of_eventuallyEq _ he
    exact φ.property.2.contDiffAt.comp z
      ((analyticAt_smul hg (⟨z,hz⟩ : ℍ)).contDiffAt.restrict_scalars ℝ)
  · have hn : z ∉ tsupport (pull g φ) := fun h => hz ((support_pull g φ).2 h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

/-- This is an original SmoothSeed, not a new class of weak tests. -/
def seed (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (φ : SmoothSeed) : SmoothSeed :=
  ⟨pull g φ, support_pull g φ, smooth_pull g hg φ⟩

@[simp] theorem seed_coe (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (φ : SmoothSeed)
    (z : ℍ) : (seed g hg φ).val z = φ.val (g • z : ℍ) := pull_coe g φ z

/-- The transported original seed has the exact transported literal Laplacian. -/
theorem hypLap_seed (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (φ : SmoothSeed)
    (z : ℍ) : hypLap (seed g hg φ).val z = hypLap φ.val (g • z : ℍ) := by
  have he : (seed g hg φ).val =ᶠ[𝓝 (z : ℂ)]
      (φ.val ∘ (fun w => (g • ofComplex w : ℍ))) := by
    filter_upwards [upper_open.mem_nhds (show (z : ℂ) ∈ upper from z.im_pos)] with w hw
    change upper.indicator (fun t => φ.val (g • ofComplex t : ℍ)) w = _
    exact Set.indicator_of_mem hw _
  exact (MobiusLaplacian.hypLap_congr he).trans
    (CuspLaplacianCovariance.hypLap_comp_smul φ.val g hg z
      (φ.property.2.of_le (by simp)).contDiffAt)

/-- Hyperbolic measure transport for the actual compact seed pairing. -/
theorem pair_integral (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (φ : SmoothSeed)
    (F : ℍ → ℂ) :
    (∫ z : ℍ, (seed g hg φ).val z * star (F z)) =
      ∫ z : ℍ, φ.val z * star (F (g⁻¹ • z)) := by
  have h := integral_smul_eq_self (μ := (volume : Measure ℍ)) (g := g)
    (fun z : ℍ => φ.val z * star (F (g⁻¹ • z)))
  simpa only [seed_coe, inv_smul_smul] using h

/-- The Laplacian pairing obeys that same actual change of variables. -/
theorem lap_pair_integral (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (φ : SmoothSeed)
    (F : ℍ → ℂ) :
    (∫ z : ℍ, hypLap (seed g hg φ).val z * star (F z)) =
      ∫ z : ℍ, hypLap φ.val z * star (F (g⁻¹ • z)) := by
  have h := integral_smul_eq_self (μ := (volume : Measure ℍ)) (g := g)
    (fun z : ℍ => hypLap φ.val z * star (F (g⁻¹ • z)))
  simpa only [hypLap_seed, inv_smul_smul] using h

end DirichletWeylBound.TransportedSmoothSeed
