module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.LinearAlgebra.Dimension.Finite

set_option maxSynthPendingDepth 3

/-!
# Smoothness of parameter integrals

`contDiffOn_integral_of_bound`: if `x ↦ f x a` is `C^n` on an open set `s` for a.e. `a`, with all
iterated
derivatives of order `≤ n` dominated locally uniformly by an integrable function, then `x ↦ ∫ f x a`
is `C^n` on `s`.
(Not in Mathlib at the pinned version.)  Universe-`0` only (the induction changes the target to `E
→L F`).
-/

@[expose] public section

namespace DirichletWeylBound.POS
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology

variable {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace α]

/-- Directional derivatives of a parametrised family are a.e.-measurable in the parameter. -/
lemma aestronglyMeasurable_fderiv_apply_param {μ : Measure α} {s : Set E} (hs : IsOpen s)
    {f : E → α → F} (hmeas : ∀ x ∈ s, AEStronglyMeasurable (f x) μ)
    (hdiff : ∀ᵐ a ∂μ, ∀ x ∈ s, DifferentiableAt ℝ (fun x => f x a) x) {x : E} (hx : x ∈ s) (v : E) :
    AEStronglyMeasurable (fun a => fderiv ℝ (fun x => f x a) x v) μ := by
  classical
  refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
    (f := fun t a => if x + t • v ∈ s then t⁻¹ • (f (x + t • v) a - f x a) else 0) ?_ ?_
  · intro t
    by_cases h : x + t • v ∈ s
    · simp only [h, if_true]
      exact ((hmeas _ h).sub (hmeas x hx)).const_smul _
    · simp only [h, if_false]
      exact aestronglyMeasurable_const
  · filter_upwards [hdiff] with a ha
    have hd := (ha x hx).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hc : HasDerivAt (fun t : ℝ => f (x + t • v) a) (fderiv ℝ (fun x => f x a) x v) 0 := by
      exact hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h1 := hasDerivAt_iff_tendsto_slope_zero.1 hc
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ s := by
      have : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
        simpa using (hl.continuousAt.tendsto)
      exact (nhdsWithin_le_nhds (this.eventually (hs.mem_nhds hx)))
    refine (h1.mono_left (nhdsWithin_mono _ (fun t (ht : 0 < t) => ne_of_gt ht))).congr' ?_
    filter_upwards [hev] with t ht
    simp [ht]

/-- The derivative of a parametrised family is a.e.-measurable in the parameter. -/
lemma aestronglyMeasurable_fderiv_param {μ : Measure α} {s : Set E} (hs : IsOpen s)
    {f : E → α → F} (hmeas : ∀ x ∈ s, AEStronglyMeasurable (f x) μ)
    (hdiff : ∀ᵐ a ∂μ, ∀ x ∈ s, DifferentiableAt ℝ (fun x => f x a) x) {x : E} (hx : x ∈ s) :
    AEStronglyMeasurable (fun a => fderiv ℝ (fun x => f x a) x) μ := by
  classical
  let b := Module.finBasis ℝ E
  have key : ∀ a, (∀ y ∈ s, DifferentiableAt ℝ (fun x => f x a) y) →
      fderiv ℝ (fun x => f x a) x =
        ∑ i, (b.coord i).toContinuousLinearMap.smulRight (fderiv ℝ (fun x => f x a) x (b i)) := by
    intro a _
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    simp [Finset.sum_apply, Module.Basis.coord_apply, Finsupp.single_apply]
  have hm : ∀ i, AEStronglyMeasurable (fun a => (b.coord i).toContinuousLinearMap.smulRight
      (fderiv ℝ (fun x => f x a) x (b i))) μ := fun i =>
    ((ContinuousLinearMap.smulRightL ℝ E F (b.coord
        i).toContinuousLinearMap).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_fderiv_apply_param hs hmeas hdiff hx (b i)))
  have hsum := Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ => hm i)
  refine hsum.congr ?_
  filter_upwards [hdiff] with a ha
  exact (key a ha).symm

/-- **Smoothness of parameter integrals.**  Let `s` be open, `f x a` be `C^n` in `x ∈ s` for a.e.
`a`, measurable in
`a`, and suppose that locally uniformly in `x₀ ∈ s` every iterated derivative of order `≤ n` is
dominated by an
integrable function of `a`.  Then `x ↦ ∫ f x a` is `C^n` on `s`. -/
theorem contDiffOn_integral_of_bound {μ : Measure α} {s : Set E} (hs : IsOpen s) :
    ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → α → F),
    (∀ x ∈ s, AEStronglyMeasurable (f x) μ) →
    (∀ᵐ a ∂μ, ContDiffOn ℝ n (fun x => f x a) s) →
    (∀ x₀ ∈ s, ∃ ε > 0, ball x₀ ε ⊆ s ∧ ∀ k ≤ n, ∃ bd : α → ℝ, Integrable bd μ ∧
      ∀ᵐ a ∂μ, ∀ x ∈ ball x₀ ε, ‖iteratedFDeriv ℝ k (fun x => f x a) x‖ ≤ bd a) →
    ContDiffOn ℝ n (fun x => ∫ a, f x a ∂μ) s := by
  intro n
  induction n with
  | zero =>
    intro F _ _ f hmeas hdiff hbd
    have hc : ContinuousOn (fun x => ∫ a, f x a ∂μ) s := by
      intro x₀ hx₀
      obtain ⟨ε, hε, hεs, hb⟩ := hbd x₀ hx₀
      obtain ⟨bd, hbi, hbb⟩ := hb 0 le_rfl
      refine (continuousAt_of_dominated (bound := bd) ?_ ?_ hbi ?_).continuousWithinAt
      · filter_upwards [hs.mem_nhds hx₀] with x hx using hmeas x hx
      · filter_upwards [ball_mem_nhds x₀ hε] with x hx
        filter_upwards [hbb] with a ha
        simpa using ha x hx
      · filter_upwards [hdiff] with a ha
        exact (ha.continuousOn.continuousAt (hs.mem_nhds hx₀))
    simpa using hc
  | succ n ih =>
    intro F _ _ f hmeas hdiff hbd
    have hdiff' : ∀ᵐ a ∂μ, DifferentiableOn ℝ (fun x => f x a) s ∧
        ContDiffOn ℝ n (fderiv ℝ (fun x => f x a)) s := by
      filter_upwards [hdiff] with a ha
      have := (contDiffOn_succ_iff_fderiv_of_isOpen hs).1 (by rw [← Nat.cast_succ]; exact ha)
      exact ⟨this.1, this.2.2⟩
    have hdiffAt : ∀ᵐ a ∂μ, ∀ x ∈ s, DifferentiableAt ℝ (fun x => f x a) x := by
      filter_upwards [hdiff'] with a ha x hx using (ha.1 x hx).differentiableAt (hs.mem_nhds hx)
    have hmeas' : ∀ x ∈ s, AEStronglyMeasurable (fun a => fderiv ℝ (fun x => f x a) x) μ :=
      fun x hx => aestronglyMeasurable_fderiv_param hs hmeas hdiffAt hx
    have hderiv : ∀ x ∈ s, HasFDerivAt (fun x => ∫ a, f x a ∂μ)
        (∫ a, fderiv ℝ (fun x => f x a) x ∂μ) x := by
      intro x₀ hx₀
      obtain ⟨ε, hε, hεs, hb⟩ := hbd x₀ hx₀
      obtain ⟨bd0, hbi0, hbb0⟩ := hb 0 (Nat.zero_le _)
      obtain ⟨bd, hbi, hbb⟩ := hb 1 (Nat.le_add_left 1 n)
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := bd)
        (F' := fun x a => fderiv ℝ (fun x => f x a) x) (ball_mem_nhds x₀ hε)
        ?_ ?_ (hmeas' x₀ hx₀) ?_ hbi ?_
      · filter_upwards [hs.mem_nhds hx₀] with x hx using hmeas x hx
      · refine hbi0.mono' (hmeas x₀ hx₀) ?_
        filter_upwards [hbb0] with a ha
        simpa using ha x₀ (mem_ball_self hε)
      · filter_upwards [hbb] with a ha x hx
        simpa using ha x hx
      · filter_upwards [hdiffAt] with a ha x hx
        exact (ha x (hεs hx)).hasFDerivAt
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt, fun h => by
        simp at h, ?_⟩
    have := ih (E →L[ℝ] F) (fun x a => fderiv ℝ (fun x => f x a) x) hmeas'
      (by filter_upwards [hdiff'] with a ha using ha.2)
      (by
        intro x₀ hx₀
        obtain ⟨ε, hε, hεs, hb⟩ := hbd x₀ hx₀
        refine ⟨ε, hε, hεs, fun k hk => ?_⟩
        obtain ⟨bd, hbi, hbb⟩ := hb (k + 1) (by omega)
        refine ⟨bd, hbi, ?_⟩
        filter_upwards [hbb] with a ha x hx
        rw [norm_iteratedFDeriv_fderiv]
        exact ha x hx)
    exact this.congr (fun x hx => (hderiv x hx).fderiv)

end DirichletWeylBound.POS
