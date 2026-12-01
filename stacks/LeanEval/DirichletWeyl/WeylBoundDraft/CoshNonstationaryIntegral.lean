module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshTailAmplitudes
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DirichletWeylBound.CoshNonstationaryIntegral
open CoshTailCoefficients CoshTailAmplitudes

def phase (x v : ℝ) : ℂ := Complex.exp (I * (x * Real.cosh v : ℝ))

lemma norm_phase (x v : ℝ) : ‖phase x v‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

lemma hasDerivAt_phase (x v : ℝ) :
    HasDerivAt (phase x) (phase x v * (I * x * (Real.sinh v : ℂ))) v := by
  convert (((Real.hasDerivAt_cosh v).const_mul x).ofReal_comp.const_mul I).cexp using 1
  · funext u
    simp only [phase, Complex.ofReal_mul]
  · simp only [phase, Complex.ofReal_mul]
    ring

lemma continuous_phase (x : ℝ) : Continuous (phase x) :=
  continuous_iff_continuousAt.mpr (fun v => (hasDerivAt_phase x v).continuousAt)

lemma integrable_exp_decay : IntegrableOn (fun v : ℝ => Real.exp (-v/2)) (Ioi (1/2 : ℝ)) := by
  convert integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) (1/2) using 1
  ext v
  congr 1
  ring

lemma integral_exp_decay : ∫ v in Ioi (1/2 : ℝ), Real.exp (-v/2) = 2 * Real.exp (-1/4) := by
  have he : (fun v : ℝ => Real.exp (-v/2)) = fun v => Real.exp ((-1/2)*v) := by
    funext v; congr 1; ring
  rw [he, integral_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0)]
  norm_num
  ring

lemma tendsto_exp_decay : Tendsto (fun v : ℝ => Real.exp (-v/2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun v : ℝ => v/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht

lemma integrable_of_decay {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi (1/2 : ℝ)))
    {B : ℝ} (_hB : 0 ≤ B) (hb : ∀ v, (1/2 : ℝ) ≤ v → ‖f v‖ ≤ B*Real.exp (-v/2)) :
    IntegrableOn f (Ioi (1/2 : ℝ)) := by
  apply (integrable_exp_decay.const_mul B).mono' (hf.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact hb v hv.le

lemma tendsto_zero_of_decay {f : ℝ → ℂ} {B : ℝ}
    (hb : ∀ v, (1/2 : ℝ) ≤ v → ‖f v‖ ≤ B*Real.exp (-v/2)) :
    Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (show Tendsto (fun v : ℝ => B*Real.exp (-v/2)) atTop (𝓝 0) by
    simpa using tendsto_exp_decay.const_mul B)
  filter_upwards [eventually_ge_atTop (1/2 : ℝ)] with v hv using hb v hv

lemma hasDerivAt_phase_divided_tail (n : ℕ) {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Ioi 0)) (x : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun u => phase x u * (invSinh u * tailJet n g u))
      (phase x v * tailJet (n+1) g v + (I*x)*(phase x v*tailJet n g v)) v := by
  refine HasDerivAt.congr_deriv ((hasDerivAt_phase x v).mul (hasDerivAt_divided_tail n hg hv)) ?_
  unfold invSinh
  have hs := sinh_ne_zero hv
  field_simp
  ring

lemma integral_recursion (n : ℕ) {g : ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (x : ℝ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ v, (1/2 : ℝ) ≤ v → ‖tailJet n g v‖ ≤ B*Real.exp (-v/2))
    (hd : ∀ v, (1/2 : ℝ) ≤ v → ‖tailJet (n+1) g v‖ ≤ D*Real.exp (-v/2)) :
    (I*x)*(∫ v in Ioi (1/2 : ℝ), phase x v*tailJet n g v) =
      -(∫ v in Ioi (1/2 : ℝ), phase x v*tailJet (n+1) g v) := by
  have hi (j : ℕ) {A : ℝ} (hA : 0 ≤ A)
      (ha : ∀ v, (1/2 : ℝ) ≤ v → ‖tailJet j g v‖ ≤ A*Real.exp (-v/2)) :
      IntegrableOn (fun v => phase x v*tailJet j g v) (Ioi (1/2 : ℝ)) := by
    apply integrable_of_decay ((continuous_phase x).continuousOn.mul
      ((contDiffOn_tailJet j hg).continuousOn.mono (fun v hv => by change (1/2 : ℝ) < v at hv; change 0 < v; linarith))) hA
    intro v hv
    change ‖phase x v * tailJet j g v‖ ≤ _
    simpa only [norm_mul, norm_phase, one_mul] using ha v hv
  have hlim : Tendsto (fun v => phase x v*(invSinh v*tailJet n g v)) atTop (𝓝 0) := by
    apply tendsto_zero_of_decay (B := (1+(Real.sinh (1/2))⁻¹)*B)
    intro v hv
    simp only [norm_mul, norm_phase, one_mul]
    calc
      _ ≤ (1+(Real.sinh (1/2))⁻¹)*(B*Real.exp (-v/2)) :=
        mul_le_mul (base_bound hv).1 (hb v hv) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun v (hv : v ∈ Ici (1/2 : ℝ)) => hasDerivAt_phase_divided_tail n hg x (by
      change (1/2 : ℝ) ≤ v at hv; linarith))
    ((hi (n+1) hD hd).add ((hi n hB hb).const_mul (I*x))) hlim
  rw [integral_add (hi (n+1) hD hd) ((hi n hB hb).const_mul (I*x)), integral_const_mul] at hh
  rw [tailJet_zero n g (show (1/2 : ℝ) ∈ Ioo 0 1 by norm_num), mul_zero, mul_zero, sub_zero] at hh
  apply eq_neg_of_add_eq_zero_left
  simpa only [add_comm] using hh

lemma exists_integral_decay_bound (N : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℝ → ℂ), ContDiffOn ℝ ∞ g (Ioi 0) → ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ N, ∀ v : ℝ, (1/2 : ℝ) ≤ v →
        ‖iteratedDeriv j g v‖ ≤ B*Real.exp (-v/2)) → ∀ x : ℝ, x ≠ 0 →
      ‖∫ v in Ioi (1/2 : ℝ), phase x v*tailJet 0 g v‖ ≤ C*B/|x|^N := by
  choose c hc hb using fun n => exists_tailJet_deriv_bound n 0
  refine ⟨c N*(2*Real.exp (-1/4)), mul_pos (hc N) (by positivity), fun g hg B hB hgb x hx => ?_⟩
  have hj (n : ℕ) (hn : n ≤ N) : ∀ v, (1/2 : ℝ) ≤ v →
      ‖tailJet n g v‖ ≤ (c n*B)*Real.exp (-v/2) := by
    intro v hv
    exact hb n g hg B hB (fun j hj u hu => hgb j (by omega) u hu) v hv
  have he (n : ℕ) (hn : n ≤ N) :
      (I*x)^n*(∫ v in Ioi (1/2 : ℝ), phase x v*tailJet 0 g v) =
      (-1 : ℂ)^n*(∫ v in Ioi (1/2 : ℝ), phase x v*tailJet n g v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hr := integral_recursion n hg x (mul_nonneg (hc n).le hB)
        (mul_nonneg (hc (n+1)).le hB) (hj n (by omega)) (hj (n+1) hn)
      calc
        _ = (I*x)*((I*x)^n*(∫ v in Ioi (1/2 : ℝ), phase x v*tailJet 0 g v)) := by ring
        _ = (I*x)*((-1 : ℂ)^n*(∫ v in Ioi (1/2 : ℝ), phase x v*tailJet n g v)) := by rw [ih (by omega)]
        _ = (-1 : ℂ)^n*((I*x)*(∫ v in Ioi (1/2 : ℝ), phase x v*tailJet n g v)) := by ring
        _ = _ := by rw [hr]; ring
  have hn := congrArg norm (he N le_rfl)
  simp only [norm_mul, norm_pow, norm_I, Complex.norm_real, Real.norm_eq_abs, norm_neg,
    norm_one, one_mul, one_pow] at hn
  have hi : ‖∫ v in Ioi (1/2 : ℝ), phase x v*tailJet N g v‖ ≤
      c N*B*(2*Real.exp (-1/4)) := by
    calc
      _ ≤ ∫ v in Ioi (1/2 : ℝ), (c N*B)*Real.exp (-v/2) := by
        apply norm_integral_le_of_norm_le (integrable_exp_decay.const_mul (c N*B))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        simpa only [norm_mul, norm_phase, one_mul] using hj N le_rfl v hv.le
      _ = _ := by rw [integral_const_mul, integral_exp_decay]
  apply (le_div_iff₀ (pow_pos (abs_pos.mpr hx) N)).mpr
  calc
    _ = ‖∫ v in Ioi (1/2 : ℝ), phase x v*tailJet N g v‖ := by rw [mul_comm, hn]
    _ ≤ _ := hi.trans_eq (by ring)

end DirichletWeylBound.CoshNonstationaryIntegral
