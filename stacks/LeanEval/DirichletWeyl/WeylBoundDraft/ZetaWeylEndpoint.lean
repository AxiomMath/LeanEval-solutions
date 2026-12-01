module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MomentDefinitions
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaSharpTruncation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ZetaWeylEndpoint

open Complex Set

/-- The remaining long Dirichlet-polynomial cancellation estimate. -/
def PolynomialWeylBound : Prop := ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 2 ≤ t →
  ‖∑ n ∈ Finset.Icc 1 ⌈t⌉₊, (n : ℂ) ^ (-(1 / 2 + I * t))‖ ≤
    A * t ^ (1 / 6 : ℝ) * (1 + Real.log t)

lemma critical_ne_one (t : ℝ) : (1 / 2 + I * (t : ℂ) : ℂ) ≠ 1 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num at hh

lemma continuous_critical_zeta : Continuous (fun t : ℝ => riemannZeta (1 / 2 + I * t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hc : ContinuousAt (fun u : ℝ => (1 / 2 : ℂ) + I * u) t :=
    continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
  exact ContinuousAt.comp (f := fun u : ℝ => (1 / 2 : ℂ) + I * u) (x := t)
    (differentiableAt_riemannZeta (critical_ne_one t)).continuousAt hc

lemma norm_zeta_neg (t : ℝ) :
    ‖riemannZeta (1 / 2 + I * (-t : ℝ))‖ = ‖riemannZeta (1 / 2 + I * t)‖ := by
  have he : (1 / 2 + I * ((-t : ℝ) : ℂ)) = starRingEnd ℂ (1 / 2 + I * t) := by simp [map_ofNat]
  rw [he, riemannZeta_conj, Complex.norm_conj]

lemma norm_zeta_abs (t : ℝ) :
    ‖riemannZeta (1 / 2 + I * t)‖ = ‖riemannZeta (1 / 2 + I * |t|)‖ := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht)]
    exact (norm_zeta_neg t).symm

lemma log_loss_absorption {t ε : ℝ} (ht : 1 ≤ t) (hε : 0 < ε) :
    t ^ (1 / 6 : ℝ) * (1 + Real.log t) ≤ (1 + 1 / ε) * t ^ (1 / 6 + ε : ℝ) := by
  have htpos : 0 < t := by linarith
  have hp : 1 ≤ t ^ ε := Real.one_le_rpow ht hε.le
  have hl := Real.log_le_rpow_div htpos.le hε
  calc
    _ ≤ t ^ (1 / 6 : ℝ) * (t ^ ε + t ^ ε / ε) :=
      mul_le_mul_of_nonneg_left (add_le_add hp hl) (by positivity)
    _ = (1 + 1 / ε) * (t ^ (1 / 6 : ℝ) * t ^ ε) := by ring
    _ = _ := by rw [← Real.rpow_add htpos]

/-- Absorb the logarithm, handle bounded heights by compactness, and use conjugation. -/
theorem zetaWeylBound_of_positive_log_bound
    (h : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 2 ≤ t →
      ‖riemannZeta (1 / 2 + I * t)‖ ≤ A * t ^ (1 / 6 : ℝ) * (1 + Real.log t)) :
    ZetaWeylBound := by
  obtain ⟨A, hA, h⟩ := h
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-2 : ℝ) 2) continuous_critical_zeta.continuousOn
  intro ε hε
  let C := max (max B 0) (A * (1 + 1 / ε))
  refine ⟨C, ?_⟩
  intro t
  have hC : 0 ≤ C := (le_max_right B 0).trans (le_max_left _ _)
  have hH : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have he : 0 ≤ (1 / 6 + ε : ℝ) := by linarith
  by_cases ht : |t| ≤ 2
  · have hsmall : t ∈ Icc (-2 : ℝ) 2 := by
      have hh := abs_le.mp ht
      exact hh
    calc
      _ ≤ B := hB t hsmall
      _ ≤ C := (le_max_left B 0).trans (le_max_left _ _)
      _ ≤ C * (1 + |t|) ^ (1 / 6 + ε) :=
        le_mul_of_one_le_right hC (Real.one_le_rpow hH he)
  · have htlarge : 2 ≤ |t| := le_of_lt (lt_of_not_ge ht)
    rw [norm_zeta_abs]
    calc
      _ ≤ A * |t| ^ (1 / 6 : ℝ) * (1 + Real.log |t|) := h |t| htlarge
      _ = A * (|t| ^ (1 / 6 : ℝ) * (1 + Real.log |t|)) := by ring
      _ ≤ A * ((1 + 1 / ε) * |t| ^ (1 / 6 + ε)) :=
        mul_le_mul_of_nonneg_left (log_loss_absorption (by linarith) hε) hA
      _ = (A * (1 + 1 / ε)) * |t| ^ (1 / 6 + ε) := by ring
      _ ≤ C * (1 + |t|) ^ (1 / 6 + ε) :=
        mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow (abs_nonneg _) (by linarith) he)
          (by positivity) hC

/-- The proved sharp truncation reduces the zeta branch to actual finite-sum cancellation. -/
theorem zetaWeylBound_of_polynomial (hpoly : PolynomialWeylBound) : ZetaWeylBound := by
  obtain ⟨A, hA, hpoly⟩ := hpoly
  obtain ⟨D, hD, herr⟩ := ZetaSharpTruncation.zeta_sharp_long_truncation
  apply zetaWeylBound_of_positive_log_bound
  refine ⟨A + D, by linarith, ?_⟩
  intro t ht
  have htone : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hp : t ^ (-(1 / 2 : ℝ)) ≤ t ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le htone (by norm_num)
  have hl : 1 ≤ 1 + Real.log t := by linarith [Real.log_nonneg htone]
  have he : t ^ (-(1 / 2 : ℝ)) ≤ t ^ (1 / 6 : ℝ) * (1 + Real.log t) :=
    hp.trans (le_mul_of_one_le_right (by positivity) hl)
  have hsum := norm_add_le
    (riemannZeta (1 / 2 + I * t) - ∑ n ∈ Finset.Icc 1 ⌈t⌉₊, (n : ℂ) ^ (-(1 / 2 + I * t)))
    (∑ n ∈ Finset.Icc 1 ⌈t⌉₊, (n : ℂ) ^ (-(1 / 2 + I * t)))
  rw [sub_add_cancel] at hsum
  have herror := herr t ht
  have hpol := hpoly t ht
  have hmul := mul_le_mul_of_nonneg_left he hD.le
  nlinarith

end DirichletWeylBound.ZetaWeylEndpoint
