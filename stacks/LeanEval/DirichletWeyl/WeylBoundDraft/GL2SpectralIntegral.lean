module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2SpectralCauchy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace DirichletWeylBound.GL2LargeMellinTail

lemma stronglyMeasurable_spectral_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j k n : ℕ)
    {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (hc0 : c ≠ 0) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    StronglyMeasurable (fun v : ℝ => iteratedDeriv n (fun u : ℝ =>
      GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) t) := by
  have h := SpectralCauchy.stronglyMeasurable_real_iteratedDeriv
    (F := fun z v => GL2ComplexWeight.scaledIntegrand χ j k z y (AFEWeight.line c v))
    (fun u => GL2InteriorWeight.continuous_line_scaledIntegrand χ j k (δ := 3/8) (by norm_num)
      (by change |(u : ℂ).im| ≤ 1/2-3/8; norm_num) hy (by linarith) hc0)
    (fun u v => analyticAt_complex_integrand_real χ j k hc y v u) n t
  simpa only [complex_integrand_real] using h

lemma integrable_spectral_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (k n : ℕ)
    {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (hc0 : c ≠ 0) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    Integrable (fun v : ℝ => iteratedDeriv n (fun u : ℝ =>
      GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) t) := by
  obtain ⟨C,hC,hb⟩ := exists_spectral_jet_majorant j k n hc hc0
  apply ((GL2InteriorWeight.integrable_envelope j k 0 hj).const_mul
    (C*y^(-c)*Real.exp (20*(j : ℝ)*|t|))).mono'
    (stronglyMeasurable_spectral_jet χ j k n hc hc0 hy t).aestronglyMeasurable
  exact Eventually.of_forall fun v => by
    simpa only [GL2InteriorWeight.envelope,zero_mul,zero_sub,neg_mul,mul_assoc] using hb χ t y hy v

lemma hasDerivAt_integral_spectral_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (k n : ℕ)
    {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (hc0 : c ≠ 0) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ v : ℝ, iteratedDeriv n (fun w : ℝ =>
      GL2AFEWeightFullDerivative.scaledIntegrand χ j k w y (AFEWeight.line c v)) u)
      (∫ v : ℝ, iteratedDeriv (n+1) (fun w : ℝ =>
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k w y (AFEWeight.line c v)) t) t := by
  obtain ⟨C,hC,hb⟩ := exists_spectral_jet_majorant j k (n+1) hc hc0
  have hbound : ∀ᵐ v : ℝ, ∀ u ∈ Metric.ball t 1,
      ‖iteratedDeriv (n+1) (fun w : ℝ => GL2AFEWeightFullDerivative.scaledIntegrand χ j k w y (AFEWeight.line c v)) u‖ ≤
        (C*y^(-c)*Real.exp (20*(j : ℝ)*(|t|+1)))*GL2InteriorWeight.envelope j k 0 v := by
    apply Eventually.of_forall
    intro v u hu
    have hu' : |u-t| < 1 := by simpa only [Metric.mem_ball,Real.dist_eq] using hu
    have hab : |u| ≤ |t|+1 := by have := abs_add_le (u-t) t; rw [sub_add_cancel] at this; linarith
    calc
      _ ≤ C*y^(-c)*Real.exp (20*(j : ℝ)*|u|)*(1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2) := hb χ u y hy v
      _ ≤ C*y^(-c)*Real.exp (20*(j : ℝ)*(|t|+1))*(1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2) := by gcongr
      _ = _ := by simp only [GL2InteriorWeight.envelope,zero_mul,zero_sub,neg_mul]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t (by norm_num : (0 : ℝ)<1))
    (Eventually.of_forall fun u => (stronglyMeasurable_spectral_jet χ j k n hc hc0 hy u).aestronglyMeasurable)
    (integrable_spectral_jet χ j hj k n hc hc0 hy t)
    (stronglyMeasurable_spectral_jet χ j k (n+1) hc hc0 hy t).aestronglyMeasurable
    hbound ((GL2InteriorWeight.integrable_envelope j k 0 hj).const_mul (C*y^(-c)*Real.exp (20*(j : ℝ)*(|t|+1))))
    (Eventually.of_forall fun v u _ => hasDerivAt_spectral_jet χ j k n hc y v u)).2

lemma iteratedDeriv_integral_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (k n : ℕ)
    {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (hc0 : c ≠ 0) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    iteratedDeriv n (fun u : ℝ => ∫ v : ℝ,
      GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) t =
      ∫ v : ℝ, iteratedDeriv n (fun u : ℝ =>
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,funext ih]
    exact (hasDerivAt_integral_spectral_jet χ j hj k n hc hc0 hy t).deriv

lemma contDiff_spectral_integral {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (hj : 1 ≤ j) (k : ℕ)
    {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (hc0 : c ≠ 0) {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => ∫ v : ℝ,
      GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [funext (iteratedDeriv_integral_eq χ j hj k n hc hc0 hy)]
  exact fun t => (hasDerivAt_integral_spectral_jet χ j hj k n hc hc0 hy t).differentiableAt

end DirichletWeylBound.GL2LargeMellinTail
