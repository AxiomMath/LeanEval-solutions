module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedMinusEstimate

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.DyadicRescale

open Complex MeasureTheory Set CoupledPoissonWeight DyadicPoisson NormalizedMinusEstimate
open scoped ContDiff

def unitScale : DyadicSeries.Scale := ((0,0),0)

def scale (n : DyadicSeries.Scale) (u : Space) : Space :=
  WithLp.toLp 2 (fun i => scales n i*u i)

theorem scale_apply (n : DyadicSeries.Scale) (u : Space) (i : Fin 3) :
    scale n u i = scales n i*u i := rfl

theorem value_scale (n : DyadicSeries.Scale) (u : Space) : value n (scale n u) = value unitScale u := by
  simp [value,DyadicSeries.weight,scales,indices,DyadicPartition.piece,scale,unitScale]

theorem product_scale (n : DyadicSeries.Scale) (u : Space) :
    scale n u 0*scale n u 1*scale n u 2 = volumeScale n*(u 0*u 1*u 2) := by
  simp only [scale_apply,volumeScale]
  ring

def profile : Space → ℝ := (NormalizedDyadicWeight.cutoff unitScale).value

theorem contDiff_profile : ContDiff ℝ ∞ profile := (NormalizedDyadicWeight.cutoff unitScale).smooth

theorem compact_profile : HasCompactSupport profile := (NormalizedDyadicWeight.cutoff unitScale).compact

/-- All derivatives of the single normalized cutoff profile are bounded independently of scales. -/
theorem exists_profile_derivative_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ u : Space, ‖iteratedFDeriv ℝ k profile u‖ ≤ C := by
  obtain ⟨C,hC⟩ := (compact_profile.iteratedFDeriv k).exists_bound_of_continuous
    (contDiff_profile.continuous_iteratedFDeriv (by simp))
  refine ⟨|C|+1,by positivity,fun u => (hC u).trans ?_⟩
  linarith [le_abs_self C]

theorem normalized_cutoff_scale (n : DyadicSeries.Scale) (u : Space) :
    (NormalizedDyadicWeight.cutoff n).value (scale n u) = profile u/Real.sqrt (volumeScale n) := by
  rw [NormalizedDyadicWeight.cutoff_value_eq,value_scale,product_scale,
    Real.sqrt_mul (volumeScale_pos n).le]
  unfold profile
  rw [NormalizedDyadicWeight.cutoff_value_eq]
  ring

def firstScale (q : ℕ) (n : DyadicSeries.Scale) : ℝ := scales n 0/q

def secondScale (q : ℕ) (d : ℝ) (n : DyadicSeries.Scale) : ℝ := d^2*scales n 1*scales n 2/(q:ℝ)^2

theorem firstVariable_scale (q : ℕ) (n : DyadicSeries.Scale) (u : Space) :
    firstVariable q (scale n u) = firstScale q n*u 0 := by
  unfold firstVariable firstScale
  rw [scale_apply]
  ring

theorem secondVariable_scale (q : ℕ) (d : ℝ) (n : DyadicSeries.Scale) (u : Space) :
    secondVariable q d (scale n u) = secondScale q d n*(u 1*u 2) := by
  unfold secondVariable secondScale
  simp only [scale_apply]
  ring

theorem besselArgument_scale (c : ℝ) (n : DyadicSeries.Scale) (u : Space) :
    besselArgument c (scale n u) = 4*Real.pi*argumentScale n c*Real.sqrt (u 0*u 1*u 2) := by
  unfold besselArgument argumentScale
  rw [product_scale,Real.sqrt_mul (volumeScale_pos n).le]
  ring

/-- Exact fixed-box representation of the true normalized coupled minus weight.
Both GL2 factors remain in the same spectral integral of `transform`. -/
theorem normalized_minus_scale {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (u : Space) :
    NormalizedDyadicWeight.minus χ T d c n (scale n u) =
      ((profile u/Real.sqrt (volumeScale n) : ℝ) : ℂ) *
        CoupledMinusDecay.transform χ T (firstScale q n*u 0) (secondScale q d n*(u 1*u 2))
          (4*Real.pi*argumentScale n c*Real.sqrt (u 0*u 1*u 2)) := by
  have he := normalized_cutoff_scale n u
  rw [NormalizedDyadicWeight.cutoff_value_eq] at he
  unfold NormalizedDyadicWeight.minus
  rw [NormalizedDyadicWeight.integrated_eq_div_sqrt]
  change DyadicPoisson.minus χ T d c n (scale n u) / _ = _
  rw [DyadicMinusBound.minus_eq,firstVariable_scale,secondVariable_scale,besselArgument_scale]
  rw [← he,Complex.ofReal_div]
  ring

end DirichletWeylBound.DyadicRescale
