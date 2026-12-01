module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2SpectralIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianMellinComplement

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace DirichletWeylBound.GL2LargeMellinTail

/-- Arbitrary spectral-height saving on the large-Mellin region, for every genuine spectral derivative.
The constant is uniform in the character, conductor, spectral parameter, and positive y. -/
lemma exists_large_mellin_tail_bound (j : ℕ) (hj : 1 ≤ j) (k n : ℕ)
    {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (hc0 : c ≠ 0) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      ∫ v : ℝ in {v | |t|/4 < |v|},
        ‖iteratedDeriv n (fun u : ℝ =>
          GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) t‖ ≤
        C*y^(-c)*(1+|t|)^(-B) := by
  obtain ⟨A,hA,hb⟩ := exists_spectral_jet_majorant j k n hc hc0
  obtain ⟨D,hD,hT⟩ := GaussianMellinComplement.exists_exterior_integral_bound j k hj
    (L := 20*(j : ℝ)) (by positivity) B
  refine ⟨A*D,mul_pos hA hD,?_⟩
  intro q χ t y hy
  have hmajor : Integrable (fun v : ℝ =>
      A*y^(-c)*Real.exp (20*(j : ℝ)*|t|)*(1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2)) := by
    simpa only [GL2InteriorWeight.envelope,zero_mul,zero_sub,neg_mul,mul_assoc] using
      (GL2InteriorWeight.integrable_envelope j k 0 hj).const_mul (A*y^(-c)*Real.exp (20*(j : ℝ)*|t|))
  calc
    _ ≤ ∫ v : ℝ in {v | |t|/4 < |v|},
        A*y^(-c)*Real.exp (20*(j : ℝ)*|t|)*(1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2) := by
      apply integral_mono (integrable_spectral_jet χ j hj k n hc hc0 hy t).norm.integrableOn
        hmajor.integrableOn
      exact hb χ t y hy
    _ = (A*y^(-c)) * (∫ v : ℝ in {v | |t|/4 < |v|},
        Real.exp (20*(j : ℝ)*|t|)*(1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2)) := by
      simp only [mul_assoc,integral_const_mul]
    _ ≤ (A*y^(-c))*(D*(1+|t|)^(-B)) := mul_le_mul_of_nonneg_left (hT t) (by positivity)
    _ = _ := by ring

lemma exists_negative_large_mellin_tail_bound (j : ℕ) (hj : 1 ≤ j) (k n : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      ∫ v : ℝ in {v | |t|/4 < |v|},
        ‖iteratedDeriv n (fun u : ℝ =>
          GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line (-1/4) v)) t‖ ≤
        C*y^(1/4 : ℝ)*(1+|t|)^(-B) := by
  simpa only [neg_div, neg_neg] using exists_large_mellin_tail_bound j hj k n (c := -1/4) (by norm_num) (by norm_num) B

lemma exists_positive_large_mellin_tail_bound (j : ℕ) (hj : 1 ≤ j) (k n m : ℕ) (hm : 1 ≤ m) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y →
      ∫ v : ℝ in {v | |t|/4 < |v|},
        ‖iteratedDeriv n (fun u : ℝ =>
          GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line (2*(m : ℝ)) v)) t‖ ≤
        C*y^(-(2*(m : ℝ)))*(1+|t|)^(-B) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact exists_large_mellin_tail_bound j hj k n (by linarith) (by positivity) B

end DirichletWeylBound.GL2LargeMellinTail
