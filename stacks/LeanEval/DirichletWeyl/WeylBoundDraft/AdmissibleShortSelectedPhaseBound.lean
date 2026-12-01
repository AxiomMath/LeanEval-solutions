module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSelectedPhaseBound
open Complex Real Set PhysicalProfileDyadic
open AdmissibleShortHGaussianNormalized AdmissibleShortRetainedHProfile AdmissibleShortRetainedHGeometry

/-- The residual phase scale on the selected large-U branch has a fixed Q² bound.
This derives the remaining physical x premise in the true compact R mass estimate. -/
theorem phase_le {q K : ℕ}[NeZero q]{T σ θ : ℝ}(hT : 1≤T)(hθ : 0≤θ)
    {v : DyadicTailSummation.Index}{e : HOctantPoisson.Signs}{k : Index 4}
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ)
    (hU : ((q:ℝ)*T)^θ≤T^2/center q v.2 (scales k)) :
    |phaseScale q v e k σ|≤(16*Real.cosh (1/4))^3*((q:ℝ)*T)^2 := by
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hQ : (1:ℝ)≤(q:ℝ)*T := one_le_mul_of_one_le_of_one_le hq hT
  have hX := center_pos q v.2 _ (scales_pos k)
  have hU1 : 1≤T^2/center q v.2 (scales k) := (Real.one_le_rpow hQ hθ).trans hU
  have hXT : center q v.2 (scales k)≤T^2 := by
    simpa only [one_mul] using (le_div_iff₀ hX).mp hU1
  have hTQ : T≤(q:ℝ)*T := le_mul_of_one_le_left (by linarith) hq
  have hXQ : center q v.2 (scales k)≤((q:ℝ)*T)^2 := hXT.trans (by nlinarith)
  have hp := product_bounds (AdmissibleShortRetainedHSelection.mem_selected.mp hk).2
  have hprod : 0≤stationary σ v.2 e (scales k) 0*stationary σ v.2 e (scales k) 1*
      stationary σ v.2 e (scales k) 2 := (by norm_num : (0:ℝ)≤(1/16)^3).trans hp.1
  unfold phaseScale
  rw [abs_of_nonneg (mul_nonneg hX.le hprod)]
  calc
    _ ≤ ((q:ℝ)*T)^2*(16*Real.cosh (1/4))^3 := mul_le_mul hXQ hp.2 hprod (by positivity)
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortSelectedPhaseBound
