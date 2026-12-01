module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ParamIntegralSmooth
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactEuclideanGreen

set_option maxSynthPendingDepth 3

/-!
# First and second derivatives of parameter integrals

`hasFDerivAt_integral_of_bound` and `fderiv_fderiv_integral`: differentiation under the integral
sign for
`x ↦ ∫ f x a`, with dominated derivatives, in the form `fderiv (∫ f) = ∫ fderiv f` and
`fderiv (fderiv (∫ f)) = ∫ fderiv (fderiv f)`.
-/

@[expose] public section

namespace DirichletWeylBound.POS
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology

variable {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace α]

/-- One differentiation under the integral sign, with domination of `f` and `fderiv f` on a ball. -/
lemma hasFDerivAt_integral_of_bound {μ : Measure α} {s : Set E} (hs : IsOpen s)
    {f : E → α → F} (hmeas : ∀ x ∈ s, AEStronglyMeasurable (f x) μ)
    (hdiff : ∀ᵐ a ∂μ, ∀ x ∈ s, DifferentiableAt ℝ (fun x => f x a) x)
    {x₀ : E} (hx₀ : x₀ ∈ s) {ε : ℝ} (hε : 0 < ε) (hεs : ball x₀ ε ⊆ s) (bd0 bd1 : α → ℝ)
    (hbi0 : Integrable bd0 μ) (hbi1 : Integrable bd1 μ)
    (hb0 : ∀ᵐ a ∂μ, ∀ x ∈ ball x₀ ε, ‖f x a‖ ≤ bd0 a)
    (hb1 : ∀ᵐ a ∂μ, ∀ x ∈ ball x₀ ε, ‖fderiv ℝ (fun x => f x a) x‖ ≤ bd1 a) :
    HasFDerivAt (fun x => ∫ a, f x a ∂μ) (∫ a, fderiv ℝ (fun x => f x a) x₀ ∂μ) x₀ ∧
      Integrable (fun a => fderiv ℝ (fun x => f x a) x₀) μ := by
  have hmeas' := aestronglyMeasurable_fderiv_param hs hmeas hdiff hx₀
  refine ⟨?_, ?_⟩
  · refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := bd1)
      (F' := fun x a => fderiv ℝ (fun x => f x a) x) (ball_mem_nhds x₀ hε)
      ?_ ?_ hmeas' ?_ hbi1 ?_)
    · filter_upwards [hs.mem_nhds hx₀] with x hx using hmeas x hx
    · refine hbi0.mono' (hmeas x₀ hx₀) ?_
      filter_upwards [hb0] with a ha using ha x₀ (mem_ball_self hε)
    · filter_upwards [hb1] with a ha x hx using ha x hx
    · filter_upwards [hdiff] with a ha x hx using (ha x (hεs hx)).hasFDerivAt
  · refine hbi1.mono' hmeas' ?_
    filter_upwards [hb1] with a ha using ha x₀ (mem_ball_self hε)

/-- **Second derivative of a parameter integral.**  Under the hypotheses of
`contDiffOn_integral_of_bound` with
`n = 2`, `D² ∫ f = ∫ D² f` (and the integrand is integrable). -/
theorem fderiv_fderiv_integral {μ : Measure α} {s : Set E} (hs : IsOpen s)
    {f : E → α → F} (hmeas : ∀ x ∈ s, AEStronglyMeasurable (f x) μ)
    (hC2 : ∀ᵐ a ∂μ, ContDiffOn ℝ 2 (fun x => f x a) s)
    (hbd : ∀ x₀ ∈ s, ∃ ε > 0, ball x₀ ε ⊆ s ∧ ∀ k ≤ 2, ∃ bd : α → ℝ, Integrable bd μ ∧
      ∀ᵐ a ∂μ, ∀ x ∈ ball x₀ ε, ‖iteratedFDeriv ℝ k (fun x => f x a) x‖ ≤ bd a)
    {x₀ : E} (hx₀ : x₀ ∈ s) :
    fderiv ℝ (fderiv ℝ (fun x => ∫ a, f x a ∂μ)) x₀ =
        ∫ a, fderiv ℝ (fderiv ℝ (fun x => f x a)) x₀ ∂μ ∧
      Integrable (fun a => fderiv ℝ (fderiv ℝ (fun x => f x a)) x₀) μ ∧
      DifferentiableAt ℝ (fderiv ℝ (fun x => ∫ a, f x a ∂μ)) x₀ := by
  have hdiff1 : ∀ᵐ a ∂μ, ∀ x ∈ s, DifferentiableAt ℝ (fun x => f x a) x := by
    filter_upwards [hC2] with a ha x hx
    exact (ha.differentiableOn (by norm_num) x hx).differentiableAt (hs.mem_nhds hx)
  have hdiff2 : ∀ᵐ a ∂μ, ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ (fun x => f x a)) x := by
    filter_upwards [hC2] with a ha x hx
    have := (contDiffOn_succ_iff_fderiv_of_isOpen hs (n := 1)).1 (by
      rw [show (1:WithTop ℕ∞) + 1 = 2 by norm_num]; exact ha)
    exact (this.2.2.differentiableOn (by norm_num) x hx).differentiableAt (hs.mem_nhds hx)
  have hmeas1 : ∀ x ∈ s, AEStronglyMeasurable (fun a => fderiv ℝ (fun x => f x a) x) μ :=
    fun x hx => aestronglyMeasurable_fderiv_param hs hmeas hdiff1 hx
  -- norms of derivatives by iterated derivatives
  have n1 : ∀ (g : E → F) (x : E), ‖fderiv ℝ g x‖ = ‖iteratedFDeriv ℝ 1 g x‖ := by
    intro g x
    rw [← norm_iteratedFDeriv_fderiv (n := 0) (𝕜 := ℝ), norm_iteratedFDeriv_zero]
  have n2 : ∀ (g : E → F) (x : E), ‖fderiv ℝ (fderiv ℝ g) x‖ = ‖iteratedFDeriv ℝ 2 g x‖ := by
    intro g x
    rw [← norm_iteratedFDeriv_fderiv (n := 1) (𝕜 := ℝ), ← norm_iteratedFDeriv_fderiv (n := 0) (𝕜 :=
        ℝ),
      norm_iteratedFDeriv_zero]
  -- first derivative of the integral, at every point of `s`
  have step1 : ∀ y ∈ s, fderiv ℝ (fun x => ∫ a, f x a ∂μ) y = ∫ a, fderiv ℝ (fun x => f x a) y ∂μ
      := by
    intro y hy
    obtain ⟨ε, hε, hεs, hb⟩ := hbd y hy
    obtain ⟨bd0, hbi0, hb0⟩ := hb 0 (by norm_num)
    obtain ⟨bd1, hbi1, hb1⟩ := hb 1 (by norm_num)
    refine (hasFDerivAt_integral_of_bound hs hmeas hdiff1 hy hε hεs bd0 bd1 hbi0 hbi1 ?_
        ?_).1.fderiv
    · filter_upwards [hb0] with a ha x hx
      simpa using ha x hx
    · filter_upwards [hb1] with a ha x hx
      rw [n1]; exact ha x hx
  obtain ⟨ε, hε, hεs, hb⟩ := hbd x₀ hx₀
  obtain ⟨bd1, hbi1, hb1⟩ := hb 1 (by norm_num)
  obtain ⟨bd2, hbi2, hb2⟩ := hb 2 le_rfl
  have key := hasFDerivAt_integral_of_bound (μ := μ) (F := E →L[ℝ] F) hs
    (f := fun x a => fderiv ℝ (fun x => f x a) x) hmeas1 hdiff2 hx₀ hε hεs bd1 bd2 hbi1 hbi2
    (by filter_upwards [hb1] with a ha x hx; rw [n1]; exact ha x hx)
    (by filter_upwards [hb2] with a ha x hx; rw [n2]; exact ha x hx)
  have hev : fderiv ℝ (fun x => ∫ a, f x a ∂μ) =ᶠ[𝓝 x₀]
      fun x => ∫ a, fderiv ℝ (fun x => f x a) x ∂μ := by
    filter_upwards [hs.mem_nhds hx₀] with y hy using step1 y hy
  exact ⟨by rw [hev.fderiv_eq]; exact key.1.fderiv, key.2,
      (key.1.differentiableAt.congr_of_eventuallyEq hev)⟩

open Complex CompactEuclideanGreen in
/-- **`hypLap` commutes with parameter integrals** (same hypotheses as `fderiv_fderiv_integral`, on
`ℂ`). -/
theorem hypLap_integral {α : Type} [MeasurableSpace α] {μ : Measure α} {s : Set ℂ} (hs : IsOpen s)
    {f : ℂ → α → ℂ} (hmeas : ∀ x ∈ s, AEStronglyMeasurable (f x) μ)
    (hC2 : ∀ᵐ a ∂μ, ContDiffOn ℝ 2 (fun x => f x a) s)
    (hbd : ∀ x₀ ∈ s, ∃ ε > 0, ball x₀ ε ⊆ s ∧ ∀ k ≤ 2, ∃ bd : α → ℝ, Integrable bd μ ∧
      ∀ᵐ a ∂μ, ∀ x ∈ ball x₀ ε, ‖iteratedFDeriv ℝ k (fun x => f x a) x‖ ≤ bd a)
    {x₀ : ℂ} (hx₀ : x₀ ∈ s) :
    hypLap (fun x => ∫ a, f x a ∂μ) x₀ = ∫ a, hypLap (fun x => f x a) x₀ ∂μ ∧
      Integrable (fun a => hypLap (fun x => f x a) x₀) μ := by
  obtain ⟨hH, hI, hD⟩ := fderiv_fderiv_integral hs hmeas hC2 hbd hx₀
  have hDa : ∀ᵐ a ∂μ, DifferentiableAt ℝ (fderiv ℝ (fun x => f x a)) x₀ := by
    filter_upwards [hC2] with a ha
    have := (contDiffOn_succ_iff_fderiv_of_isOpen hs (n := 1)).1
      (by rw [show (1:WithTop ℕ∞) + 1 = 2 by norm_num]; exact ha)
    exact (this.2.2.differentiableOn (by norm_num) x₀ hx₀).differentiableAt (hs.mem_nhds hx₀)
  -- `D (D g v) w = D² g w v`
  have hDD : ∀ (g : ℂ → ℂ), DifferentiableAt ℝ (fderiv ℝ g) x₀ → ∀ v w : ℂ,
      D (D g v) w x₀ = fderiv ℝ (fderiv ℝ g) x₀ w v := by
    intro g hg v w
    unfold D
    rw [fderiv_clm_apply hg (differentiableAt_const v)]
    simp
  have hIw : ∀ v w : ℂ, Integrable (fun a => fderiv ℝ (fderiv ℝ (fun x => f x a)) x₀ w v) μ := by
    intro v w
    have h1 : Integrable (fun a => fderiv ℝ (fderiv ℝ (fun x => f x a)) x₀ w) μ :=
      (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) w).integrable_comp hI
    exact (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp h1
  have hint : ∀ v w : ℂ, D (D (fun x => ∫ a, f x a ∂μ) v) w x₀ =
      ∫ a, fderiv ℝ (fderiv ℝ (fun x => f x a)) x₀ w v ∂μ := by
    intro v w
    rw [hDD _ hD]
    have h1 : Integrable (fun a => fderiv ℝ (fderiv ℝ (fun x => f x a)) x₀ w) μ :=
      (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℂ) w).integrable_comp hI
    rw [hH, ContinuousLinearMap.integral_apply hI, ContinuousLinearMap.integral_apply h1]
  have hpt : ∀ a, (hDa' : DifferentiableAt ℝ (fderiv ℝ (fun x => f x a)) x₀) →
      hypLap (fun x => f x a) x₀ = (x₀.im : ℂ)^2 * -(fderiv ℝ (fderiv ℝ (fun x => f x a)) x₀ 1 1 +
        fderiv ℝ (fderiv ℝ (fun x => f x a)) x₀ I I) := by
    intro a ha
    unfold hypLap lap
    rw [hDD _ ha, hDD _ ha]
  refine ⟨?_, ?_⟩
  · have hrhs : ∫ a, hypLap (fun x => f x a) x₀ ∂μ = ∫ a, (x₀.im : ℂ)^2 * -(fderiv ℝ (fderiv ℝ (fun
      x => f x a)) x₀ 1 1 +
        fderiv ℝ (fderiv ℝ (fun x => f x a)) x₀ I I) ∂μ :=
      integral_congr_ae (by filter_upwards [hDa] with a ha using hpt a ha)
    rw [hrhs, integral_const_mul, integral_neg, integral_add (hIw 1 1) (hIw I I)]
    unfold hypLap lap
    rw [hint, hint]
  · have : (fun a => hypLap (fun x => f x a) x₀) =ᵐ[μ] fun a => (x₀.im : ℂ)^2 *
        -(fderiv ℝ (fderiv ℝ (fun x => f x a)) x₀ 1 1 + fderiv ℝ (fderiv ℝ (fun x => f x a)) x₀ I
            I) := by
      filter_upwards [hDa] with a ha using hpt a ha
    exact (((hIw 1 1).add (hIw I I)).neg.const_mul _).congr this.symm

end DirichletWeylBound.POS
