module
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactSmoothSeries
open Set Filter Function
open scoped Topology ContDiff

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def HasCompactBounds (f : ι → E → F) : Prop :=
  ∀ K : Set E, IsCompact K → ∃ b : ι → ℝ, Summable b ∧ ∀ i x, x ∈ K → ‖f i x‖ ≤ b i

omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F] in
lemma summable {f : ι → E → F} (hb : HasCompactBounds f) (x : E) :
    Summable (fun i => f i x) := by
  obtain ⟨b,hb,h⟩ := hb {x} isCompact_singleton
  exact hb.of_norm_bounded (fun i => h i x (mem_singleton x))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma continuous_tsum {f : ι → E → F} (hc : ∀ i, Continuous (f i))
    (hb : HasCompactBounds f) : Continuous (fun x => ∑' i, f i x) := by
  have h : SummableLocallyUniformlyOn f univ := by
    apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_univ
    intro K _ hK
    exact hb K hK
  exact continuousOn_univ.mp ((hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    h.hasSumLocallyUniformlyOn).continuousOn (Filter.Frequently.of_forall
      (fun s => (continuous_finsetSum s (fun i _ => hc i)).continuousOn)))

lemma hasFDerivAt_tsum {f : ι → E → F} {f' : ι → E → E →L[ℝ] F}
    (hd : ∀ i x, HasFDerivAt (f i) (f' i x) x) (hb : HasCompactBounds f')
    (x : E) (hs : Summable (fun i => f i x)) :
    HasFDerivAt (fun p => ∑' i, f i p) (∑' i, f' i x) x := by
  obtain ⟨b,hb,h⟩ := hb (Metric.closedBall x 1) (isCompact_closedBall x 1)
  exact hasFDerivAt_tsum_of_isPreconnected hb Metric.isOpen_ball (convex_ball x 1).isPreconnected
    (fun i p _ => hd i p) (fun i p hp => h i p (Metric.ball_subset_closedBall hp))
    (Metric.mem_ball_self zero_lt_one) hs (Metric.mem_ball_self zero_lt_one)

lemma iteratedFDeriv_tsum {f : ι → E → F} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ k : ℕ, HasCompactBounds (fun i => iteratedFDeriv ℝ k (f i))) (k : ℕ) :
    iteratedFDeriv ℝ k (fun p => ∑' i, f i p) = fun p => ∑' i, iteratedFDeriv ℝ k (f i) p := by
  induction k with
  | zero =>
    funext p
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
  | succ k ih =>
    have hbd : HasCompactBounds (fun i p => fderiv ℝ (iteratedFDeriv ℝ k (f i)) p) := by
      intro K hK
      obtain ⟨b,hb',h⟩ := hb (k+1) K hK
      refine ⟨b,hb',fun i p hp => ?_⟩
      simpa only [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.norm_map, comp_apply]
        using h i p hp
    simp_rw [iteratedFDeriv_succ_eq_comp_left, ih]
    funext p
    simp only [comp_apply]
    have hd (i : ι) (q : E) : HasFDerivAt (iteratedFDeriv ℝ k (f i))
        (fderiv ℝ (iteratedFDeriv ℝ k (f i)) q) q :=
      ((hf i).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k)).differentiableAt.hasFDerivAt
    rw [(hasFDerivAt_tsum hd hbd p (summable (hb k) p)).fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E) F).symm.toContinuousLinearEquiv.map_tsum

lemma contDiff_tsum {f : ι → E → F} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ k : ℕ, HasCompactBounds (fun i => iteratedFDeriv ℝ k (f i))) :
    ContDiff ℝ ∞ (fun p => ∑' i, f i p) := by
  rw [contDiff_iff_continuous_differentiable]
  constructor
  · intro m _
    rw [iteratedFDeriv_tsum hf hb]
    exact continuous_tsum (fun i => (hf i).continuous_iteratedFDeriv (by simp)) (hb m)
  · intro m _
    rw [iteratedFDeriv_tsum hf hb]
    intro p
    have hd (i : ι) (q : E) : HasFDerivAt (iteratedFDeriv ℝ m (f i))
        (fderiv ℝ (iteratedFDeriv ℝ m (f i)) q) q :=
      ((hf i).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top m)).differentiableAt.hasFDerivAt
    refine (hasFDerivAt_tsum hd ?_ p (summable (hb m) p)).differentiableAt
    intro K hK
    obtain ⟨b,hb',h⟩ := hb (m+1) K hK
    refine ⟨b,hb',fun i q hq => ?_⟩
    simpa only [iteratedFDeriv_succ_eq_comp_left, LinearIsometryEquiv.norm_map, comp_apply]
      using h i q hq

end DirichletWeylBound.CompactSmoothSeries
