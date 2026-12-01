module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteTranslationDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelfFrickeProfiles

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteTranslationProfiles
open Complex UpperHalfPlane MeasureTheory Set Filter Asymptotics
open CompactEuclideanGreen CompactQuotientGreen FiniteTranslationDecay SelfFrickeProfiles
open scoped Topology ContDiff

/-- Actual finite translation jets supply both required scalar exponential-decay bounds. -/
lemma decay {ι : Type*} [Fintype ι] (w : ι → ℂ) (r : ι → ℝ) {F : ℍ → ℂ}
    (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper) {c : ℝ}
    (hb : ∀ n : ℕ, ∃ C : ℝ, 0<C ∧ ∀ x y : ℝ, 1≤y →
      ‖iteratedDeriv n (fun a : ℝ => F (ofComplex (⟨a,y⟩:ℂ))) x‖≤C*Real.exp (-c*y)) :
    (axis (value w r F) =O[atTop] (fun y : ℝ => Real.exp (-c*y))) ∧
    (horizontal (value w r F) =O[atTop] (fun y : ℝ => Real.exp (-c*y))) := by
  have hz (y : ℝ) : (⟨0,y⟩:ℂ)=Complex.I*y := by apply Complex.ext <;> simp
  constructor
  · obtain ⟨C,hC,hb⟩ := hb 0
    obtain ⟨B,_hB,hB⟩ := norm_jet w r hF 0 hC hb
    apply IsBigO.of_bound B
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    simpa only [iteratedDeriv_zero,hz,axis,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hB 0 y hy
  · obtain ⟨C,hC,hb⟩ := hb 1
    obtain ⟨B,_hB,hB⟩ := norm_jet w r hF 1 hC hb
    apply IsBigO.of_bound B
    filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    change ‖D (coord (value w r F)) 1 (Complex.I*y)‖≤_
    rw [←hz,FrickeHorizontalDerivative.D_horizontal (smooth_value w r hF) 0 y (by linarith)]
    simpa only [iteratedDeriv_one,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hB 0 y hy

end DirichletWeylBound.FiniteTranslationProfiles
