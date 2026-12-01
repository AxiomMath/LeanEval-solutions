module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.JointSmoothIntegral
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Pointwise measurable smooth families have measurable derivative operators in finite dimension. -/
theorem stronglyMeasurable_fderiv {α H E : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : α → H → E) (hm : ∀ x, StronglyMeasurable (fun t => F t x))
    (hd : ∀ t, Differentiable ℝ (F t)) (x : H) :
    StronglyMeasurable (fun t => fderiv ℝ (F t) x) := by
  have hv (v : H) : StronglyMeasurable (fun t => fderiv ℝ (F t) x v) := by
    apply stronglyMeasurable_of_tendsto (atTop : Filter ℕ)
      (f := fun n t => (n : ℝ) • (F t (x + (n : ℝ)⁻¹ • v) - F t x))
    · intro n
      exact (hm _ |>.sub (hm _)).const_smul _
    · rw [tendsto_pi_nhds]
      intro t
      exact ((hd t x).hasFDerivAt.lim_real v).comp tendsto_natCast_atTop_atTop
  let b := Module.finBasis ℝ H
  have he (L : H →L[ℝ] E) : L = ∑ i : Fin (Module.finrank ℝ H),
      ContinuousLinearMap.smulRightL ℝ H E
        ((ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap) (L (b i)) := by
    ext v
    simp only [sum_apply, ContinuousLinearMap.smulRightL_apply_apply]
    change L v = ∑ i, b.repr v i • L (b i)
    calc
      L v = L (∑ i, b.repr v i • b i) := congrArg L (b.sum_repr v).symm
      _ = _ := by simp only [map_sum, map_smul]
  have hs : StronglyMeasurable (fun t => ∑ i : Fin (Module.finrank ℝ H),
      ContinuousLinearMap.smulRightL ℝ H E
        ((ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap) (fderiv ℝ (F t) x (b i))) := by
    convert Finset.stronglyMeasurable_sum Finset.univ
      (fun i _ => (ContinuousLinearMap.smulRightL ℝ H E
        ((ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap)).continuous.comp_stronglyMeasurable (hv (b i))) using 1
    funext t
    simp
  convert hs using 1
  funext t
  exact he _

/-- All spatial derivative jets are measurable without any derivative-measurability assumption. -/
theorem stronglyMeasurable_iteratedFDeriv {α H E : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : α → H → E) (hm : ∀ x, StronglyMeasurable (fun t => F t x))
    (hd : ∀ t, ContDiff ℝ ∞ (F t)) (k : ℕ) (x : H) :
    StronglyMeasurable (fun t => iteratedFDeriv ℝ k (F t) x) := by
  induction k generalizing x with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ H E).symm.continuous.comp_stronglyMeasurable (hm x)
  | succ k ih =>
    have hf := stronglyMeasurable_fderiv (fun t => iteratedFDeriv ℝ k (F t)) ih
      (fun t => (show ContDiff ℝ ∞ (iteratedFDeriv ℝ k (F t)) from
        (hd t).iteratedFDeriv_right (by simp)).differentiable (by simp)) x
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => H) E).symm.continuous.comp_stronglyMeasurable hf

/-- Actual all-order differentiation of a dominated smooth spectral family. -/
theorem hasFTaylorSeries_integral_of_dominated_jets {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure α) (F : α → H → ℂ)
    (hF : ∀ t, ContDiff ℝ ∞ (F t))
    (hmeas : ∀ (k : ℕ) (x : H), AEStronglyMeasurable (fun t => iteratedFDeriv ℝ k (F t) x) μ)
    (hbound : ∀ k : ℕ, ∃ g : α → ℝ, Integrable g μ ∧
      ∀ (t : α) (x : H), ‖iteratedFDeriv ℝ k (F t) x‖ ≤ g t) :
    HasFTaylorSeriesUpTo ∞ (fun x => ∫ t : α, F t x ∂μ)
      (fun x k => ∫ t : α, iteratedFDeriv ℝ k (F t) x ∂μ) := by
  have hi (k : ℕ) (x : H) : Integrable (fun t => iteratedFDeriv ℝ k (F t) x) μ := by
    obtain ⟨g,hg,hgF⟩ := hbound k
    exact hg.mono' (hmeas k x) (Eventually.of_forall (fun t => hgF t x))
  have hd (k : ℕ) (x : H) :
      HasFDerivAt (fun y => ∫ t : α, iteratedFDeriv ℝ k (F t) y ∂μ)
        (∫ t : α, iteratedFDeriv ℝ (k+1) (F t) x ∂μ).curryLeft x := by
    let L : (H [×(k+1)]→L[ℝ] ℂ) ≃ₗᵢ[ℝ] (H →L[ℝ] H [×k]→L[ℝ] ℂ) :=
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => H) ℂ
    obtain ⟨g,hg,hgF⟩ := hbound (k+1)
    have hc : AEStronglyMeasurable (fun t => L (iteratedFDeriv ℝ (k+1) (F t) x)) μ :=
      L.continuous.comp_aestronglyMeasurable (hmeas (k+1) x)
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
      (F := fun y t => iteratedFDeriv ℝ k (F t) y)
      (F' := fun y t => L (iteratedFDeriv ℝ (k+1) (F t) y))
      (Filter.univ_mem) (Eventually.of_forall (hmeas k)) (hi k x) hc
      (Eventually.of_forall (fun t y _ => (L.norm_map _).trans_le (hgF t y))) hg
      (Eventually.of_forall (fun t y _ => (hF t).ftaylorSeries.fderiv k (by exact_mod_cast ENat.natCast_lt_top k) y))
    have hcomm := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := H [×(k+1)]→L[ℝ] ℂ) (F := H →L[ℝ] H [×k]→L[ℝ] ℂ)
      L.toLinearIsometry (fun t : α => iteratedFDeriv ℝ (k+1) (F t) x)
    change (∫ t : α, L (iteratedFDeriv ℝ (k+1) (F t) x) ∂μ) =
      L (∫ t : α, iteratedFDeriv ℝ (k+1) (F t) x ∂μ) at hcomm
    change HasFDerivAt _ (L (∫ t : α, iteratedFDeriv ℝ (k+1) (F t) x ∂μ)) x
    rw [← hcomm]
    exact hd
  constructor
  · intro x
    rw [ContinuousMultilinearMap.curry0_apply,ContinuousMultilinearMap.integral_apply (hi 0 x)]
    simp
  · intro k _ x
    exact hd k x
  · intro k _
    have hdiff : Differentiable ℝ (fun x => ∫ t : α, iteratedFDeriv ℝ k (F t) x ∂μ) :=
      fun x => (hd k x).differentiableAt
    exact hdiff.continuous

/-- Joint smoothness of all parameter derivatives of a jointly smooth family. -/
theorem contDiff_partial_jets {H A E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : H × A → E} (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : H × A => iteratedFDeriv ℝ k (fun y => F (y,p.2)) p.1) := by
  induction k with
  | zero =>
    change ContDiff ℝ ∞ (fun p => (continuousMultilinearCurryFin0 ℝ H E).symm (F p))
    exact (continuousMultilinearCurryFin0 ℝ H E).symm.toContinuousLinearEquiv.contDiff.comp hF
  | succ k ih =>
    have hh : ContDiff ℝ ∞ (fun p : (H × A) × H =>
        iteratedFDeriv ℝ k (fun y => F (y,p.1.2)) p.2) :=
      ih.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have hd := ContDiff.fderiv (f := fun (p : H × A) y =>
      iteratedFDeriv ℝ k (fun z => F (z,p.2)) y) hh
      (g := fun p : H × A => p.1) contDiff_fst (by simp : ∞ + 1 ≤ ∞)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => H) E).symm.toContinuousLinearEquiv.contDiff.comp hd

/-- Uniform spatial compact support turns genuine smooth joint jets into integrable bounds. -/
theorem hasFTaylorSeries_integral_compact {H A : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    {F : H × A → ℂ} (hF : ContDiff ℝ ∞ F)
    {K : Set H} {L : Set A} (hK : IsCompact K) (hL : IsCompact L)
    (hzero : ∀ p : H × A, p ∉ K ×ˢ L → F p = 0) :
    HasFTaylorSeriesUpTo ∞ (fun y => ∫ x, F (y,x) ∂μ)
      (fun y k => ∫ x, iteratedFDeriv ℝ k (fun z => F (z,x)) y ∂μ) := by
  have hs (x : A) : ContDiff ℝ ∞ (fun y => F (y,x)) :=
    hF.comp (contDiff_id.prodMk contDiff_const)
  have hjzero (k : ℕ) (p : H × A) (hp : p ∉ K ×ˢ L) :
      iteratedFDeriv ℝ k (fun z => F (z,p.2)) p.1 = 0 := by
    by_cases hx : p.2 ∈ L
    · have hy : p.1 ∉ K := fun hy => hp ⟨hy,hx⟩
      by_contra hn
      apply hy
      apply hK.isClosed.closure_subset_iff.mpr _ (support_iteratedFDeriv_subset k hn)
      intro y hyn
      by_contra hy'
      exact hyn (hzero (y,p.2) (fun h => hy' h.1))
    · have he : (fun z => F (z,p.2)) = 0 := by
        funext z
        exact hzero (z,p.2) (fun h => hx h.2)
      simp only [he, iteratedFDeriv_zero, Pi.zero_apply]
  apply hasFTaylorSeries_integral_of_dominated_jets μ (fun x y => F (y,x)) hs
  · intro k y
    exact ((contDiff_partial_jets hF k).continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro k
    obtain ⟨C,hC⟩ := (hK.prod hL).exists_bound_of_continuousOn
      (contDiff_partial_jets hF k).continuous.continuousOn
    refine ⟨L.indicator (fun _ => max C 0),
      (integrableOn_const hL.measure_lt_top.ne).integrable_indicator hL.measurableSet, ?_⟩
    intro x y
    by_cases hx : x ∈ L
    · rw [Set.indicator_of_mem hx]
      by_cases hy : y ∈ K
      · exact (hC (y,x) ⟨hy,hx⟩).trans (le_max_left _ _)
      · rw [hjzero k (y,x) (fun h => hy h.1), norm_zero]
        exact le_max_right _ _
    · rw [Set.indicator_of_notMem hx, hjzero k (y,x) (fun h => hx h.2), norm_zero]

/-- Joint smoothness and one fixed compact integration support imply smooth parameter integration. -/
theorem contDiff_integral_uniform_support {H A : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] [HasContDiffBump H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (μ : Measure A) [IsFiniteMeasureOnCompacts μ]
    {F : H × A → ℂ} (hF : ContDiff ℝ ∞ F)
    {L : Set A} (hL : IsCompact L) (hzero : ∀ y x, x ∉ L → F (y,x) = 0) :
    ContDiff ℝ ∞ (fun y => ∫ x, F (y,x) ∂μ) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let ψ : ContDiffBump y := ⟨1,2,by norm_num,by norm_num⟩
  let G : H × A → ℂ := fun p => (ψ p.1 : ℂ) * F p
  have hG : ContDiff ℝ ∞ G :=
    (Complex.ofRealCLM.contDiff.comp (ψ.contDiff.comp contDiff_fst)).mul hF
  have hj := hasFTaylorSeries_integral_compact μ hG ψ.hasCompactSupport hL
    (fun p hp => by
      by_cases hy : p.1 ∈ tsupport ψ
      · simp only [G, hzero p.1 p.2 (fun hx => hp ⟨hy,hx⟩), mul_zero]
      · have he : ψ p.1 = 0 := image_eq_zero_of_notMem_tsupport hy
        simp only [G,he,Complex.ofReal_zero,zero_mul])
  apply hj.contDiff.contDiffAt.congr_of_eventuallyEq
  filter_upwards [ψ.eventuallyEq_one] with z hz
  simp only [G,hz,Pi.one_apply,Complex.ofReal_one,one_mul]

end DirichletWeylBound.JointSmoothIntegral
