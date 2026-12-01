module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SecondOrderWronskian
import Mathlib.Analysis.Calculus.Deriv.Mul
import LeanEval.DirichletWeyl.WeylBoundDraft.FundamentalPairRepresentation
import LeanEval.DirichletWeyl.WeylBoundDraft.SecondOrderUniqueness
import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedTailExclusion

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.DecayingSolutionClassification
open Set Filter MeasureTheory SecondOrderWronskian
open scoped Topology ENNReal

/-- Exponential decay in one normalization implies a zero limit in the growing normalization. -/
theorem scaled_decay {a : ℝ} (ha : 0 < a) {k : ℝ → ℂ} {c : ℂ}
    (hk : Tendsto (fun y => (Real.exp (a*y):ℂ)*k y) atTop (𝓝 c)) :
    Tendsto (fun y => (Real.exp (-a*y):ℂ)*k y) atTop (𝓝 0) := by
  have he : Tendsto (fun y : ℝ => (Real.exp (-a*y):ℂ)) atTop (𝓝 0) := by
    have h := Complex.continuous_ofReal.tendsto 0 |>.comp
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha))
    simpa only [Function.comp_def, neg_mul, Complex.ofReal_zero, id_eq] using h
  have h := he.mul (he.mul hk)
  simp only [zero_mul] at h
  apply h.congr
  intro y
  have hi : (Real.exp (-a*y):ℂ)*(Real.exp (a*y):ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
    simp
  calc
    (Real.exp (-a*y):ℂ)*((Real.exp (-a*y):ℂ)*((Real.exp (a*y):ℂ)*k y)) =
      (Real.exp (-a*y):ℂ)*(((Real.exp (-a*y):ℂ)*(Real.exp (a*y):ℂ))*k y) := by ring
    _ = _ := by rw [hi,one_mul]

/-- Genuine weighted-L² selection for an actual normalized growing companion, followed by global
classical uniqueness. Every hypothesis concerns literal solutions, limits, or integrals. -/
theorem classify {a Y : ℝ} (ha : 0 < a) (hY : 0 ≤ Y)
    {V u u₁ k k₁ g g₁ : ℝ → ℂ} (hV : ContinuousOn V (Ioi 0))
    (hu : ∀ x > 0, HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x > 0, HasDerivAt u₁ (V x*u x) x)
    (hk : ∀ x > 0, HasDerivAt k (k₁ x) x)
    (hk₁ : ∀ x > 0, HasDerivAt k₁ (V x*k x) x)
    (hg : ∀ x > Y, HasDerivAt g (g₁ x) x)
    (hg₁ : ∀ x > Y, HasDerivAt g₁ (V x*g x) x)
    {b : ℝ} (hb : Y < b) (hw : wronskian g g₁ k k₁ b = 1)
    {c d : ℂ} (hkl : Tendsto (fun y => (Real.exp (a*y):ℂ)*k y) atTop (𝓝 c))
    (hgl : Tendsto (fun y => (Real.exp (-a*y):ℂ)*g y) atTop (𝓝 d)) (hd : d ≠ 0)
    {B₀ : ℝ} (hfin : (∫⁻ y in Ioi B₀, ENNReal.ofReal (‖u y‖^2/y^2)) < ∞) :
    ∃ A : ℂ, ∀ y > 0, u y = A*k y := by
  have hpos {x : ℝ} (hx : Y < x) : 0 < x := lt_of_le_of_lt hY hx
  obtain ⟨A,B,he⟩ := FundamentalPairRepresentation.represent
    (hV.mono (Ioi_subset_Ioi hY))
    (fun x hx => hu x (hpos hx)) (fun x hx => hu₁ x (hpos hx))
    (fun x hx => hk x (hpos hx)) (fun x hx => hk₁ x (hpos hx)) hg hg₁ hb hw
  have hlim : Tendsto (fun y => (Real.exp (-a*y):ℂ)*u y) atTop (𝓝 (B*d)) := by
    have h := ((scaled_decay ha hkl).const_mul A).add (hgl.const_mul B)
    simp only [mul_zero,zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop Y] with y hy
    rw [(he y hy).1]
    ring
  have hB : B = 0 := (mul_eq_zero.mp (WeightedTailExclusion.limit_eq_zero ha hlim hfin)).resolve_right hd
  have hv (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t => A*k t) (A*k₁ x) x := (hk x hx).const_mul A
  have hv₁ (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t => A*k₁ t) (V x*(A*k x)) x := by
    refine ((hk₁ x hx).const_mul A).congr_deriv ?_
    ring
  have h0 : u b = A*k b := by simpa only [hB,zero_mul,add_zero] using (he b hb).1
  have h1 : u₁ b = A*k₁ b := by simpa only [hB,zero_mul,add_zero] using (he b hb).2
  exact ⟨A,fun y hy => (SecondOrderUniqueness.eq hV hu hu₁ hv hv₁ (hpos hb) h0 h1 y hy).1⟩

end DirichletWeylBound.DecayingSolutionClassification
