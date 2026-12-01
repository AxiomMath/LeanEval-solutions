module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKLargeAsymptoticBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKSpatialJets

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BesselKLargeAsymptotic
open Filter
open scoped Topology

/-- The actual first argument derivative has the negative leading asymptotic. -/
theorem tendsto_scaled_K1 (ν : ℂ) :
    Tendsto (fun x : ℝ => ((Real.sqrt x*Real.exp x : ℝ) : ℂ)*BesselKSpatialJets.K1 ν x)
      atTop (𝓝 (-((Real.sqrt (Real.pi/2) : ℝ) : ℂ))) := by
  have h := ((tendsto_scaled_K (ν+1)).add (tendsto_scaled_K (ν-1))).neg.div_const 2
  convert h using 1
  · ext x
    simp only [BesselKSpatialJets.K1]
    ring
  · congr 1
    ring

/-- The original radial profile has a positive real exponential normalization at infinity. -/
theorem tendsto_exp_mul_radial (ν : ℂ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => ((Real.exp (a*y) : ℝ) : ℂ)*BesselKSpatialJets.radial ν a y)
      atTop (𝓝 ((Real.sqrt (Real.pi/2)/Real.sqrt a : ℝ) : ℂ)) := by
  have h := ((tendsto_scaled_K ν).comp
    (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id)).div_const (Real.sqrt a : ℂ)
  rw [← Complex.ofReal_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simp only [Function.comp_apply,id_eq]
  rw [BesselKSpatialJets.radial_eq ν a hy,Real.sqrt_mul ha.le]
  have hn : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne'
  simp only [Complex.ofReal_mul]
  field_simp

end DirichletWeylBound.BesselKLargeAsymptotic
