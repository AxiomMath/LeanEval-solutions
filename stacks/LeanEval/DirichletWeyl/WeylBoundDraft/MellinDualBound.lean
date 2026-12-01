module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinSliceCoordinates
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedDualSlice
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMellinShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MellinDualBound
open Complex Real MeasureTheory Set ProductMellin MellinSliceCoordinates
open scoped Topology ContDiff FourierTransform

/-- True radial Mellin decay yields a product of spectral and transverse decay factors. -/
theorem slice_majorant {f : Space 4 → ℂ} (σ : Fin 4 → ℝ) {B : ℝ}
    (_hB : 0 ≤ B) (hb : ∀ t : Space 4, (1+‖t‖)^10*‖verticalSpectrum f σ t‖ ≤ B)
    (r : ℝ) (u : Fin 3 → ℝ) :
    ‖verticalSpectrum f σ (point r u)‖ ≤ (64*B/(1+‖u‖)^6)/(1+|r|)^4 := by
  have hu : 1+‖u‖ ≤ 2*(1+‖point r u‖) := by linarith [norm_offset_le r u]
  have hr : 1+|r| ≤ 1+‖point r u‖ := by linarith [abs_parameter_le r u]
  have hm : (1+|r|)^4*(1+‖u‖)^6*‖verticalSpectrum f σ (point r u)‖ ≤ 64*B := by
    calc
      _ ≤ (1+‖point r u‖)^4*(2*(1+‖point r u‖))^6*‖verticalSpectrum f σ (point r u)‖ := by gcongr
      _ = 2^6*((1+‖point r u‖)^4*(1+‖point r u‖)^6*‖verticalSpectrum f σ (point r u)‖) := by
        rw [mul_pow]
        generalize (1+‖point r u‖) = z
        ring
      _ = 64*((1+‖point r u‖)^10*‖verticalSpectrum f σ (point r u)‖) := by rw [← pow_add]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb _) (by norm_num)
  apply (le_div_iff₀ (by positivity : 0 < (1+|r|)^4)).mpr
  apply (le_div_iff₀ (by positivity : 0 < (1+‖u‖)^6)).mpr
  nlinarith only [hm]

/-- Exact continuity of the actual smooth compact Mellin coefficient along each signed slice. -/
theorem continuous_spectrum_slice {f : Space 4 → ℂ} {a b : Fin 4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ i, 0 < a i) (hs : Function.support f ⊆ box a b)
    (σ : Fin 4 → ℝ) (u : Fin 3 → ℝ) :
    Continuous (fun r : ℝ => verticalSpectrum f σ (point r u)) := by
  have hc : Continuous (verticalSpectrum f σ) := by
    rw [verticalSpectrum_eq,spectrum_eq_fourier]
    exact (𝓕 (logSchwartz hf ha hs σ)).continuous.comp (continuous_const_smul _)
  exact hc.comp (by unfold point; fun_prop)

/-- The transverse offset has degree at most two when the moment loss is at most one. -/
theorem offset_power_le {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (u : Fin 3 → ℝ) :
    (1+∑ i : Fin 4, |offset u i|)^(1+ε) ≤ 9*(1+‖u‖)^2 := by
  have hsum : (∑ i : Fin 4, |offset u i|) ≤ 3*‖u‖ := by
    simp only [offset,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,abs_zero,add_zero]
    have h0 := norm_le_pi_norm u (0 : Fin 3)
    have h1 := norm_le_pi_norm u (1 : Fin 3)
    have h2 := norm_le_pi_norm u (2 : Fin 3)
    simp only [Real.norm_eq_abs] at h0 h1 h2
    linarith
  calc
    _ ≤ (3*(1+‖u‖))^(1+ε) := by gcongr; linarith
    _ ≤ (3*(1+‖u‖))^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg u]) (by linarith)
    _ = _ := by rw [Real.rpow_two,mul_pow]; norm_num

/-- Quantitative full four-dimensional Mellin bound from the genuine signed dual moments.
The finite-field hypothesis remains explicit; the norm/integral/Fubini steps are actual. -/
theorem exists_mellin_bound {A : ℝ} (hA : 2 ≤ A)
    (hprime : PrimeFieldCharacterSumBound A) (r ε : ℝ) (hr : 1/2 < r)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (w : (ZMod q)ˣ)
      (f : Space 4 → ℂ) (a b : Fin 4 → ℝ), ContDiff ℝ ∞ f →
      (∀ i, 0 < a i) → Function.support f ⊆ box a b →
      ∀ (σ : Fin 4 → ℝ), (∀ i, r ≤ σ i) → ∀ B : ℝ, 0 ≤ B →
      (∀ t : Space 4, (1+‖t‖)^10*‖verticalSpectrum f σ t‖ ≤ B) →
      ‖∫ t : Space 4, verticalSpectrum f σ t*SignedHDual.nonprincipal χ w (verticalLine σ t)‖ ≤
        C*B*(q : ℝ)^(3/2+ε) := by
  obtain ⟨D,hD,hdual⟩ := WeightedDualSlice.exists_weighted_bound hA hprime r ε hr hε
  have hkernel : Integrable (fun u : Fin 3 → ℝ => 1/(1+‖u‖)^4) := by
    have hi : Integrable (fun u : Fin 3 → ℝ => (1+‖u‖)^(-((4 : ℕ):ℝ))) :=
      integrable_one_add_norm (by norm_num : (Module.finrank ℝ (Fin 3 → ℝ) : ℝ) < 4)
    simpa only [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,one_div] using hi
  let J : ℝ := ∫ u : Fin 3 → ℝ, 1/(1+‖u‖)^4
  have hJ : 0 ≤ J := integral_nonneg (fun u => by positivity)
  refine ⟨64*9*D*(1+J),by positivity,?_⟩
  intro q _ hq χ hχ w f a b hf ha hs σ hσ B hB hdecay
  let F : Space 4 → ℂ := fun t => verticalSpectrum f σ t*SignedHDual.nonprincipal χ w (verticalLine σ t)
  have hFi : Integrable F := ProductMellinShift.integrable_integrand_of_lower hq χ hχ w hf ha hs hr σ hσ
  have hbi (u : Fin 3 → ℝ) : ‖∫ x : ℝ, F (point x u)‖ ≤
      (64*9*D*B*(q : ℝ)^(3/2+ε))*(1/(1+‖u‖)^4) := by
    obtain ⟨hi,hb⟩ := hdual q hq χ hχ w σ (offset u) hσ
    have h := (WeightedDualSlice.weighted_integral_le hq χ hχ w σ (offset u)
      (fun i => hr.trans_le (hσ i)) _ (64*B/(1+‖u‖)^6) (by positivity) hi hb
      (continuous_spectrum_slice hf ha hs σ u).aestronglyMeasurable
      (fun x => slice_majorant σ hB hdecay x u)).2
    have he : (fun x : ℝ => F (point x u)) = (fun x : ℝ =>
        verticalSpectrum f σ (point x u)*SignedHDual.nonprincipal χ w (DualLProduct.verticalSlice σ (offset u) x)) := by
      funext x
      simp only [F,verticalLine_point]
    rw [he]
    apply h.trans
    calc
      _ ≤ (64*B/(1+‖u‖)^6)*(D*(q : ℝ)^(3/2+ε)*(9*(1+‖u‖)^2)) := by
        gcongr
        exact offset_power_le hε.le hε1 u
      _ = _ := by field_simp
  rw [show (fun t : Space 4 => verticalSpectrum f σ t*SignedHDual.nonprincipal χ w (verticalLine σ t)) = F from rfl,
    integral_eq_point hFi]
  have hinner : Integrable (fun u : Fin 3 → ℝ => ∫ x : ℝ, F (point x u)) :=
    (integrable_point hFi).integral_prod_right
  calc
    _ ≤ ∫ u : Fin 3 → ℝ, ‖∫ x : ℝ, F (point x u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : Fin 3 → ℝ, (64*9*D*B*(q : ℝ)^(3/2+ε))*(1/(1+‖u‖)^4) :=
      integral_mono hinner.norm (hkernel.const_mul _) hbi
    _ = (64*9*D*B*(q : ℝ)^(3/2+ε))*J := integral_const_mul _ _
    _ ≤ _ := by
      have hn : 0 ≤ 64*9*D*B*(q : ℝ)^(3/2+ε) := by positivity
      nlinarith

end DirichletWeylBound.MellinDualBound
