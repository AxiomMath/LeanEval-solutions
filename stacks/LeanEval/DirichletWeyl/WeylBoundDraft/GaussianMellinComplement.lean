module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace DirichletWeylBound.GaussianMellinComplement

noncomputable def envelope (j k : ℕ) (K v : ℝ) : ℝ :=
  (1+|v|)^k * Real.exp (K*|v|-2*(j : ℝ)*v^2)

lemma envelope_nonneg (j k : ℕ) (K : ℝ) (v : ℝ) : 0 ≤ envelope j k K v := by unfold envelope; positivity

lemma envelope_le_gaussian (j k : ℕ) (K : ℝ) (hj : 1 ≤ j) (v : ℝ) :
    envelope j k K v ≤ Real.exp (((k : ℝ) + K) ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : (1 + |v|) ^ k ≤ Real.exp ((k : ℝ) * |v|) := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |v|)
      (by simpa [add_comm] using Real.add_one_le_exp |v|) k
    simpa only [← Real.exp_nat_mul] using h
  have he : (k : ℝ) * |v| + (K * |v| - 2 * (j : ℝ) * v ^ 2) ≤
      ((k : ℝ) + K) ^ 2 / 2 - (1 / 2 : ℝ) * v ^ 2 := by
    nlinarith [sq_nonneg (|v| - ((k : ℝ) + K)), sq_abs v,
      mul_nonneg (show 0 ≤ 2 * (j : ℝ) - 1 by linarith) (sq_nonneg v)]
  calc
    envelope j k K v ≤ Real.exp ((k : ℝ) * |v|) *
        Real.exp (K * |v| - 2 * (j : ℝ) * v ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = Real.exp ((k : ℝ) * |v| + (K * |v| - 2 * (j : ℝ) * v ^ 2)) :=
      (Real.exp_add _ _).symm
    _ ≤ Real.exp (((k : ℝ) + K) ^ 2 / 2 - (1 / 2 : ℝ) * v ^ 2) := Real.exp_le_exp.mpr he
    _ = _ := by simp only [Real.exp_sub, neg_mul, Real.exp_neg, div_eq_mul_inv]

lemma integrable_envelope (j k : ℕ) (K : ℝ) (hj : 1 ≤ j) : Integrable (envelope j k K) := by
  apply ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Real.exp (((k : ℝ) + K) ^ 2 / 2))).mono'
    (by apply Continuous.aestronglyMeasurable; unfold envelope; fun_prop)
  exact Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (envelope_nonneg j k K v)]
    exact envelope_le_gaussian j k K hj v

lemma height_rpow_le_exp (B t : ℝ) : (1+|t|)^B ≤ Real.exp (|B| *|t|) := by
  have hp : 0 < 1+|t| := by positivity
  have hl : 0 ≤ Real.log (1+|t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  rw [Real.rpow_def_of_pos hp]
  apply Real.exp_le_exp.mpr
  have hh : Real.log (1+|t|) ≤ |t| := by simpa using Real.log_le_sub_one_of_pos hp
  calc
    Real.log (1+|t|)*B ≤ Real.log (1+|t|)*|B| := mul_le_mul_of_nonneg_left (le_abs_self B) hl
    _ ≤ |t| *|B| := mul_le_mul_of_nonneg_right hh (abs_nonneg B)
    _ = _ := mul_comm _ _

lemma exterior_pointwise (j k : ℕ) {L : ℝ} (hL : 0 ≤ L) (B t v : ℝ)
    (hv : |t|/4 < |v|) :
    Real.exp (L*|t|)*(1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2) ≤
      (1+|t|)^(-B)*envelope j k (4*(|B|+L)) v := by
  have hp : 0 < (1+|t|)^B := Real.rpow_pos_of_pos (by positivity) _
  have hh : (1+|t|)^B*Real.exp (L*|t|) ≤ Real.exp (4*(|B|+L)*|v|) := by
    calc
      _ ≤ Real.exp (|B| *|t|)*Real.exp (L*|t|) := mul_le_mul_of_nonneg_right (height_rpow_le_exp B t) (Real.exp_pos _).le
      _ = Real.exp ((|B|+L)*|t|) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have h : |t| ≤ 4*|v| := by linarith
        have := mul_le_mul_of_nonneg_left h (add_nonneg (abs_nonneg B) hL)
        nlinarith)
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+|t|)]
  rw [inv_mul_eq_div,le_div_iff₀ hp]
  calc
    _ = ((1+|t|)^B*Real.exp (L*|t|))*((1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2)) := by ring
    _ ≤ Real.exp (4*(|B|+L)*|v|)*((1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2)) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by unfold envelope; simp only [Real.exp_sub,neg_mul,Real.exp_neg]; ring

lemma exists_exterior_integral_bound (j k : ℕ) (hj : 1 ≤ j) {L : ℝ} (hL : 0 ≤ L) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ∫ v : ℝ in {v | |t|/4 < |v|}, Real.exp (L*|t|)*(1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2) ≤
        C*(1+|t|)^(-B) := by
  let E := envelope j k (4*(|B|+L))
  refine ⟨|∫ v : ℝ, E v|+1, by positivity, ?_⟩
  intro t
  have hi : Integrable E := integrable_envelope j k _ hj
  have hi0 : Integrable (fun v : ℝ => Real.exp (L*|t|)*(1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2)) := by
    simpa only [envelope,zero_mul,zero_sub,neg_mul,mul_assoc] using (integrable_envelope j k 0 hj).const_mul (Real.exp (L*|t|))
  calc
    _ ≤ ∫ v : ℝ in {v | |t|/4 < |v|}, (1+|t|)^(-B)*E v := by
      apply setIntegral_mono_on hi0.integrableOn (hi.const_mul _).integrableOn
        (measurableSet_lt continuous_const.measurable continuous_abs.measurable)
      exact fun v hv => exterior_pointwise j k hL B t v hv
    _ ≤ ∫ v : ℝ, (1+|t|)^(-B)*E v := integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun v => mul_nonneg (Real.rpow_nonneg (by positivity) _) (envelope_nonneg j k _ v)) (hi.const_mul _)
    _ = (1+|t|)^(-B)*(∫ v : ℝ, E v) := integral_const_mul _ _
    _ ≤ (|∫ v : ℝ, E v|+1)*(1+|t|)^(-B) := by
      have := le_abs_self (∫ v : ℝ, E v)
      have : (∫ v : ℝ, E v) ≤ |∫ v : ℝ, E v|+1 := by linarith
      nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1+|t|) (-B)]

end DirichletWeylBound.GaussianMellinComplement
