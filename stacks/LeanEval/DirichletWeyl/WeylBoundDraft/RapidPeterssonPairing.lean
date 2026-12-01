module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HalfPlaneRapidDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.RapidPeterssonPairing
open UpperHalfPlane Complex MeasureTheory HalfPlaneRapidDecay

def weight (odd : Bool) (τ : ℍ) : ℝ := if odd then (Real.sqrt τ.im)⁻¹ else Real.sqrt τ.im

lemma weight_pos (odd : Bool) (τ : ℍ) : 0 < weight odd τ := by
  unfold weight
  split_ifs <;> positivity [τ.im_pos]

lemma continuous_weight (odd : Bool) : Continuous (weight odd) := by
  cases odd
  · exact UpperHalfPlane.continuous_im.sqrt
  · exact UpperHalfPlane.continuous_im.sqrt.inv₀ (fun τ => (Real.sqrt_pos.mpr τ.im_pos).ne')

lemma weight_bound (odd : Bool) (τ : ℍ) (hτ : 1/2 ≤ τ.im) : weight odd τ ≤ 8*τ.im^2 := by
  cases odd
  · exact (sqrt_le_four_sq hτ).trans (by nlinarith [sq_nonneg τ.im])
  · change (Real.sqrt τ.im)⁻¹ ≤ _
    have hs : 1/2 ≤ Real.sqrt τ.im := by
      have h := Real.sq_sqrt τ.im_pos.le
      have hn := Real.sqrt_nonneg τ.im
      nlinarith
    have hi : (Real.sqrt τ.im)⁻¹ ≤ 2 := by
      simpa only [one_div,inv_div,div_one,inv_inv] using
        one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) hs
    exact hi.trans (by nlinarith [sq_nonneg (τ.im-1/2)])

lemma fdo_height {τ : ℍ} (hτ : τ ∈ ModularGroup.fdo) : (1/2:ℝ) ≤ τ.im := by
  have h := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hτ
  nlinarith [τ.im_pos]

def density (odd : Bool) (F G : ℍ → ℂ) (τ : ℍ) : ℂ := (weight odd τ : ℂ)*F τ*star (G τ)

def massDensity (odd : Bool) (F : ℍ → ℂ) (τ : ℍ) : ℝ := weight odd τ*‖F τ‖^2

lemma rapid_density (odd : Bool) {F G : ℍ → ℂ} (hF : Rapid F) (hG : Rapid G) : Rapid (density odd F G) := by
  obtain ⟨B,hB,hb⟩ := hG.bounded
  have h := hF.polynomial_mul (fun τ => star (G τ)) 0 hB (by
    intro τ hτ
    simpa only [norm_star,pow_zero,mul_one] using hb τ hτ)
  have hw := h.polynomial_mul (fun τ => (weight odd τ : ℂ)) 2 (by norm_num : (0:ℝ) ≤ 8) (by
    intro τ hτ
    simpa only [Complex.norm_real,Real.norm_of_nonneg (weight_pos odd τ).le] using weight_bound odd τ hτ)
  simpa only [Rapid,density,mul_assoc,mul_comm,mul_left_comm] using hw

lemma continuous_density (odd : Bool) {F G : ℍ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    Continuous (density odd F G) :=
  ((Complex.continuous_ofReal.comp (continuous_weight odd)).mul hF).mul hG.star

lemma integrable_density (odd : Bool) {F G : ℍ → ℂ} (hF : Continuous F) (hG : Continuous G)
    (hdF : Rapid F) (hdG : Rapid G) : IntegrableOn (density odd F G) ModularGroup.fdo := by
  obtain ⟨B,hB,hb⟩ := (rapid_density odd hdF hdG).bounded
  apply (integrableOn_const HyperbolicQuotient.volume_fdo_lt_top.ne (C := B)).mono'
    (continuous_density odd hF hG).aestronglyMeasurable
  exact (ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet).mono (fun τ hτ => hb τ (fdo_height hτ))

lemma massDensity_nonneg (odd : Bool) (F : ℍ → ℂ) (τ : ℍ) : 0 ≤ massDensity odd F τ :=
  mul_nonneg (weight_pos odd τ).le (sq_nonneg _)

lemma density_self (odd : Bool) (F : ℍ → ℂ) (τ : ℍ) :
    density odd F F τ = (massDensity odd F τ : ℂ) := by
  simp only [density,massDensity,Complex.ofReal_mul,Complex.ofReal_pow,Complex.star_def,mul_assoc,Complex.mul_conj']

lemma integrable_massDensity (odd : Bool) {F : ℍ → ℂ} (hF : Continuous F) (hdF : Rapid F) :
    IntegrableOn (massDensity odd F) ModularGroup.fdo := by
  change Integrable (fun τ => massDensity odd F τ) (volume.restrict ModularGroup.fdo)
  have h := (integrable_density odd hF hF hdF hdF).norm
  simpa only [density_self,Complex.norm_real,Real.norm_of_nonneg (massDensity_nonneg odd F _)] using h

end DirichletWeylBound.RapidPeterssonPairing
