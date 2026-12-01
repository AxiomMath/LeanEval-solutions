module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspMellinSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspScatteringHolomorphy
open Complex Set Filter AllCuspLogPackets AllCuspDoubleCosets AllCuspDoubleCosetKernel
open AllCuspMellinSeries AllCuspPositiveLift
open scoped Topology
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma one_le_lowerLeft (i j : SingularCusp χ) (d : Classes χ i j) :
    1 ≤ |lowerLeft χ i j d| := by
  exact le_trans (by exact_mod_cast (modulus χ i j d).property) (modulus_le_lowerLeft χ i j d)

/-- The logarithmic factor in the true complex derivative of a geometric coefficient. -/
def logFactor (i j : SingularCusp χ) (d : Classes χ i j) : ℂ :=
  -2 * (Real.log |lowerLeft χ i j d| : ℂ)

lemma hasDerivAt_coefficient (i j : SingularCusp χ) (d : Classes χ i j) (s : ℂ) :
    HasDerivAt (fun z=>coefficient χ i j z d)
      (logFactor χ i j d * coefficient χ i j s d) s := by
  have hc : ((|lowerLeft χ i j d| : ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_pos.mpr (lowerLeft_nonzero χ i j d)).ne'
  have h := (((hasDerivAt_id s).const_mul (2:ℂ)).neg.const_cpow (Or.inl hc)).const_mul
    (EffectiveNebentypus.character χ (representative χ i j d).val)
  have e : (fun z => coefficient χ i j z d) = fun y =>
      EffectiveNebentypus.character χ (representative χ i j d).val *
        ((|lowerLeft χ i j d| : ℝ) : ℂ) ^ (-(2 * y)) := by
    funext z
    first | rfl | simp [coefficient]
  rw [e]
  refine h.congr_deriv ?_
  have e2 : coefficient χ i j s d = EffectiveNebentypus.character χ (representative χ i j d).val *
        ((|lowerLeft χ i j d| : ℝ) : ℂ) ^ (-(2 * s)) := congrFun e s
  rw [e2]
  simp only [logFactor, Pi.neg_apply, id_eq, Complex.ofReal_log (abs_nonneg _)]
  ring

lemma norm_coefficient_le (i j : SingularCusp χ) (d : Classes χ i j)
    {σ : ℝ} {s : ℂ} (hs : σ ≤ s.re) :
    ‖coefficient χ i j s d‖ ≤ |lowerLeft χ i j d|^(-(2*σ)) := by
  rw [norm_coefficient]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_lowerLeft χ i j d) (by linarith)

/-- Uniform convergence on the entire closed right half-plane, with actual finite partial sums. -/
lemma tendstoUniformlyOn_series (i j : SingularCusp χ) {σ : ℝ} (hσ : 1 < σ) :
    TendstoUniformlyOn (fun D : Finset (Classes χ i j) => fun s => ∑ d ∈ D, coefficient χ i j s d)
      (fun s => ∑' d, coefficient χ i j s d) atTop {s : ℂ | σ ≤ s.re} := by
  exact tendstoUniformlyOn_tsum (summable_real_weight χ i j hσ)
    (fun d s hs=>norm_coefficient_le χ i j d hs)

lemma differentiableOn_series (i j : SingularCusp χ) {σ : ℝ} (hσ : 1 < σ) :
    DifferentiableOn ℂ (fun s => ∑' d, coefficient χ i j s d) {s : ℂ | σ < s.re} := by
  exact Complex.differentiableOn_tsum_of_summable_norm (summable_real_weight χ i j hσ)
    (fun d s _ => (hasDerivAt_coefficient χ i j d s).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)
    (fun d s hs=>norm_coefficient_le χ i j d hs.le)

lemma differentiableAt_series (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (fun z => ∑' d, coefficient χ i j z d) s := by
  apply (differentiableOn_series χ i j (σ:=(1+s.re)/2) (by linarith)).differentiableAt
  exact (isOpen_lt continuous_const continuous_re).mem_nhds (by dsimp; linarith)

lemma analyticAt_series (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (fun z => ∑' d, coefficient χ i j z d) s := by
  exact DifferentiableOn.analyticAt (fun z hz=>
    (differentiableAt_series χ i j hz).differentiableWithinAt)
    ((isOpen_lt continuous_const continuous_re).mem_nhds hs)

/-- The frozen scattering definition is holomorphic on its genuine convergence half-plane. -/
lemma differentiableAt_scattering (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (scattering χ i j) s := by
  have hg : DifferentiableAt ℂ Gamma (s-1/2) := by
    apply differentiableAt_Gamma
    intro n h
    have hh := congrArg Complex.re h
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    norm_num at hh
    linarith
  have hgi := differentiable_one_div_Gamma s
  refine DifferentiableAt.congr_of_eventuallyEq
    ((((hg.comp s (differentiableAt_id.sub_const (1/2:ℂ))).const_mul (Real.sqrt Real.pi:ℂ)).mul hgi).mul
      (differentiableAt_series χ i j hs)) (Filter.Eventually.of_forall fun z => ?_)
  simp [scattering,div_eq_mul_inv]

lemma analyticAt_scattering (i j : SingularCusp χ) {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (scattering χ i j) s := by
  exact DifferentiableOn.analyticAt (fun z hz=>
    (differentiableAt_scattering χ i j hz).differentiableWithinAt)
    ((isOpen_lt continuous_const continuous_re).mem_nhds hs)

end DirichletWeylBound.AllCuspScatteringHolomorphy
