module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCompactCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPoincareSeries
public import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspidalCoreCutoff
open CompactPoincareSeries CuspCompactCore Set
open scoped Topology ContDiff Manifold

/-- A genuine smooth compact cutoff in the coordinate upper half-plane, equal to one
on any chosen compact upstairs core. -/
theorem exists_cutoff (K : Set UpperHalfPlane) (hK : IsCompact K) :
    ∃ η : ℂ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ upper ∧ (∀ w, 0 ≤ η w ∧ η w ≤ 1) ∧
      ∀ z ∈ K, η z = 1 := by
  let L := UpperHalfPlane.coe '' K
  have hL : IsCompact L := hK.image UpperHalfPlane.continuous_coe
  have hLU : L ⊆ upper := by rintro _ ⟨z,_,rfl⟩; exact z.im_pos
  have hU : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨V,hVo,hLV,hVU⟩ := hL.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hLU)
  obtain ⟨r,hr⟩ := hL.isBounded.subset_ball (0 : ℂ)
  obtain ⟨η,hη,hηrange,hηsupport,hηone⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓘(ℝ, ℂ)) (n := (⊤ : ℕ∞))
      (hVo.inter Metric.isOpen_ball) hL.isClosed (Set.subset_inter hLV hr)
  have hs : tsupport η = closure (V ∩ Metric.ball 0 r) := by rw [tsupport,hηsupport]
  refine ⟨η,contMDiff_iff_contDiff.mp hη,?_,?_,?_,fun z hz => (hηone z).mp ⟨z,hz,rfl⟩⟩
  · rw [HasCompactSupport,hs]
    exact (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_closure
      (closure_minimal (Set.inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
  · rw [hs]
    exact (closure_mono Set.inter_subset_left).trans hVU
  · intro w
    exact hηrange ⟨w,rfl⟩

/-- The cutoff covers the full actual finite core at height qY, with every atlas tile retained. -/
theorem exists_core_cutoff {q : ℕ} [NeZero q] (Y : ℝ) :
    ∃ η : ℂ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ upper ∧ (∀ w, 0 ≤ η w ∧ η w ≤ 1) ∧
      ∀ z ∈ coreCover q Y, η z = 1 :=
  exists_cutoff _ (coreCover_compact Y)

end DirichletWeylBound.CuspidalCoreCutoff
