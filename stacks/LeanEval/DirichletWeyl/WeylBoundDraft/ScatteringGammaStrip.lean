module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaBetaRatio
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompletedZetaScattering

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScatteringGammaStrip
open Complex Real
open scoped ComplexConjugate

lemma gamma_ratio {s : ℂ} (hs : 0 < s.re) :
    Gammaℝ (2 * s - 1) / Gammaℝ (2 * s) =
      (Real.sqrt Real.pi : ℂ) * Gamma (s - 1 / 2) / Gamma s := by
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hsqrt : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [Gammaℝ_def, Gammaℝ_def, show (2 * s - 1) / 2 = s - 1 / 2 by ring,
    show (2 * s) / 2 = s by ring, hsqrt]
  have he : -(2 * s - 1) / 2 = (1 / 2 : ℂ) + (-(2 * s) / 2) := by ring
  rw [he, cpow_add _ _ hp]
  field_simp

lemma norm_gammaReal_ratio (u v : ℂ) :
    ‖Gammaℝ u / Gammaℝ v‖ =
      Real.pi ^ ((v.re - u.re) / 2) * ‖Gamma (u / 2) / Gamma (v / 2)‖ := by
  rw [Gammaℝ_def, Gammaℝ_def, norm_div, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, norm_div]
  have he : (v.re - u.re) / 2 = (-u / 2).re - (-v / 2).re := by simp; ring
  rw [he, Real.rpow_sub Real.pi_pos]
  ring

lemma reflected_gamma_norm (σ t : ℝ) :
    ‖Gammaℝ (2 - 2 * ((σ : ℂ) + I * t)) / Gammaℝ (2 * ((σ : ℂ) + I * t))‖ =
      Real.pi ^ (2 * σ - 1) *
        ‖Gamma (((1 - σ : ℝ) : ℂ) + I * t) / Gamma ((σ : ℂ) + I * t)‖ := by
  rw [norm_gammaReal_ratio]
  have h1 : (2 - 2 * ((σ : ℂ) + I * t)) / 2 =
      conj (((1 - σ : ℝ) : ℂ) + I * t) := by
    simp only [ofReal_sub, ofReal_one, map_add, map_sub, map_one, conj_ofReal,
      map_mul, conj_I]
    ring
  rw [h1, Gamma_conj, norm_div, norm_conj,
    show 2 * ((σ : ℂ) + I * t) / 2 = (σ : ℂ) + I * t by ring, norm_div]
  congr 2
  simp
  ring

/-- Both completed-zeta numerator representations have a uniform Gamma quotient
on their respective compact real strips. -/
lemma exists_gamma_strip_bound : ∃ C : ℝ, 1 ≤ C ∧
    (∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 4 →
      ‖Gammaℝ (2 - 2 * ((σ : ℂ) + I * t)) / Gammaℝ (2 * ((σ : ℂ) + I * t))‖ ≤ C) ∧
    (∀ σ t : ℝ, 3 / 4 ≤ σ → σ ≤ 5 / 4 →
      ‖Gammaℝ (2 * ((σ : ℂ) + I * t) - 1) / Gammaℝ (2 * ((σ : ℂ) + I * t))‖ ≤ C) := by
  obtain ⟨K, hK, hk⟩ := GammaBetaRatio.exists_compact_ratio_bound
  let C := (1 + Real.pi + Real.sqrt Real.pi) * K
  have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
  have hsqrt : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by linarith
  refine ⟨C, ?_, ?_, ?_⟩
  · dsimp [C]
    nlinarith
  · intro σ t hσ hσ1
    rw [reflected_gamma_norm]
    have hg := hk (1 - σ) σ t ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hp : Real.pi ^ (2 * σ - 1) ≤ Real.pi := by
      simpa using Real.rpow_le_rpow_of_exponent_le hpi (by linarith : 2 * σ - 1 ≤ 1)
    calc
      _ ≤ Real.pi * K := mul_le_mul hp hg (norm_nonneg _) Real.pi_pos.le
      _ ≤ C := by dsimp [C]; nlinarith
  · intro σ t hσ hσ1
    rw [gamma_ratio (by simp; linarith), mul_div_assoc, norm_mul,
      norm_real, Real.norm_eq_abs, abs_of_nonneg hsqrt]
    have he : (σ : ℂ) + I * t - 1 / 2 = ((σ - 1 / 2 : ℝ) : ℂ) + I * t := by push_cast; ring
    rw [he]
    have hg := hk (σ - 1 / 2) σ t ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    calc
      _ ≤ Real.sqrt Real.pi * K := mul_le_mul_of_nonneg_left hg hsqrt
      _ ≤ C := by dsimp [C]; nlinarith

end DirichletWeylBound.ScatteringGammaStrip
