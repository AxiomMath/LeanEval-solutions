module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.WeilInvariance
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddWeight

set_option maxSynthPendingDepth 3

/-!
# The `S`-multiplier of the theta kernel is `c · y^{±1/2}`

(.)  `s(τ) = sFactor N b τ * normalizer N` satisfies `s² = -i τ` (even) resp. `s² = -i τ⁻¹`
(odd), is
continuous on `ℍ`, hence (connectedness of `ℍ`) `s = c · τ^{±1/2}` for a constant `c`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane TernaryThetaFourierInversion TernaryThetaAffineCoordinates TernaryThetaOddWeight

variable (N : ℕ) [NeZero N]

lemma continuous_coefficient (i : Fin 3) :
    Continuous (fun τ : ℍ => TernaryThetaFourierIntegral.coefficient τ i) := by
  have h1 : Continuous (fun τ : ℍ => (τ.im : ℂ)) := Complex.continuous_ofReal.comp
      UpperHalfPlane.continuous_im
  have h2 : Continuous (fun τ : ℍ => (τ.re : ℂ)) := Complex.continuous_ofReal.comp
      UpperHalfPlane.continuous_re
  fin_cases i <;> simp only [TernaryThetaFourierIntegral.coefficient] <;> fun_prop

lemma continuous_inverted : Continuous inverted := by
  have : Continuous (fun τ : ℍ => (-(τ : ℂ))⁻¹) :=
    (UpperHalfPlane.continuous_coe.neg).inv₀ (fun τ => neg_ne_zero.mpr τ.ne_zero)
  refine UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr ?_
  simpa [Function.comp_def, inverted] using this

lemma continuous_factor : Continuous factor := by
  unfold factor
  refine continuous_const.mul (continuous_finset_prod _ fun i _ => ?_)
  refine Continuous.cpow (continuous_const.div (continuous_coefficient i)
    (fun τ => TernaryThetaFourierInversion.coefficient_ne_zero τ i)) continuous_const (fun τ => ?_)
  left
  have h := TernaryThetaFourierIntegral.coefficient_re_pos τ i
  simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have := Complex.normSq_pos.mpr (TernaryThetaFourierInversion.coefficient_ne_zero τ i)
  positivity

lemma continuous_sFactor (b : Bool) : Continuous (sFactor N b) := by
  have hsq : Continuous (fun τ : ℍ => (Real.sqrt τ.im : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp UpperHalfPlane.continuous_im)
  have hi : Continuous (fun τ : ℍ => (inverted τ : ℂ)) := UpperHalfPlane.continuous_coe.comp
      continuous_inverted
  have hsq' : Continuous (fun τ : ℍ => (Real.sqrt (inverted τ).im : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (UpperHalfPlane.continuous_im.comp
        continuous_inverted))
  have hr : ∀ τ : ℍ, ((τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := fun τ =>
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos τ.im_pos _).ne'
  have hp : Continuous (fun τ : ℍ => ((τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((UpperHalfPlane.continuous_im).rpow_const (fun _ => Or.inr (by
        norm_num)))
  have hp' : Continuous (fun τ : ℍ => (((inverted τ).im ^ (3 / 2 : ℝ) : ℝ) : ℂ)) :=
    hp.comp continuous_inverted
  cases b
  · unfold sFactor TernaryThetaRectangularEvenPoisson.normalizedSFactor
    refine ((hsq'.div hsq fun τ => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr τ.im_pos).ne').mul
      continuous_const).mul (continuous_factor.comp continuous_inverted)
  · unfold sFactor TernaryThetaRectangularVectorPoisson.normalizedSFactor
    refine ((hp'.div hp hr).mul continuous_const).mul
      ((continuous_factor.comp continuous_inverted).div (hi.star) fun τ => ?_)
    simpa using (inverted τ).ne_zero

lemma sFactor_even_sq (τ : ℍ) :
    (sFactor N false τ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ)) ^ 2 = -Complex.I * (τ
        : ℂ) := by
  have hn := TernaryThetaAffineSourceUnitary.normalizer_sq N
  have hn' : ((TernaryThetaAffineSourceUnitary.normalizer N : ℂ)) ^ 2 =
      2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2 := by exact_mod_cast hn
  have hh := inverted_height_ratio τ
  have hsq : ((Real.sqrt (inverted τ).im : ℂ) / (Real.sqrt τ.im : ℂ)) ^ 2 =
      ((Complex.normSq (τ : ℂ) : ℝ) : ℂ)⁻¹ := by
    rw [div_pow]
    have a1 : (Real.sqrt (inverted τ).im : ℂ) ^ 2 = ((inverted τ).im : ℂ) := by
      exact_mod_cast Real.sq_sqrt (inverted τ).im_pos.le
    have a2 : (Real.sqrt τ.im : ℂ) ^ 2 = (τ.im : ℂ) := by
      exact_mod_cast Real.sq_sqrt τ.im_pos.le
    rw [a1, a2]
    exact_mod_cast hh
  have hf := TernaryThetaOddWeight.factor_square (inverted τ)
  have ht := τ.ne_zero
  have hb : star (τ : ℂ) ≠ 0 := by simpa using ht
  have hw : (width N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos (width N)).ne'
  have hp : (period N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos (period N)).ne'
  have hns : ((Complex.normSq (τ : ℂ) : ℝ) : ℂ) = star (τ : ℂ) * τ := by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  unfold sFactor TernaryThetaRectangularEvenPoisson.normalizedSFactor
  rw [mul_pow, mul_pow, mul_pow, hsq, hf, hn', inverted_coe, hns]
  simp only [star_neg, star_inv₀]
  field_simp

lemma sFactor_odd_sq (τ : ℍ) :
    (sFactor N true τ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ)) ^ 2 = -Complex.I * (τ :
        ℂ)⁻¹ := by
  have hn := TernaryThetaAffineSourceUnitary.normalizer_sq N
  have hn' : ((TernaryThetaAffineSourceUnitary.normalizer N : ℂ)) ^ 2 =
      2 * (width N : ℂ) ^ 2 * (period N : ℂ) ^ 2 := by exact_mod_cast hn
  have hv : (((inverted τ).im ^ (3 / 2 : ℝ) / τ.im ^ (3 / 2 : ℝ)) ^ 2) =
      (Complex.normSq (τ : ℂ))⁻¹ ^ 3 := by
    rw [div_pow, TernaryThetaOddWeight.height_three_half_square _ (inverted τ).im_pos,
      TernaryThetaOddWeight.height_three_half_square _ τ.im_pos, ← div_pow,
      TernaryThetaOddWeight.inverted_height_ratio]
  have hv' : ((((inverted τ).im ^ (3 / 2 : ℝ) : ℝ) : ℂ) / ((τ.im ^ (3 / 2 : ℝ) : ℝ) : ℂ)) ^ 2 =
      (((Complex.normSq (τ : ℂ) : ℝ) : ℂ)⁻¹) ^ 3 := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_pow, hv]; push_cast; rfl
  have hf := TernaryThetaOddWeight.odd_factor_inverted_square τ
  have ht := τ.ne_zero
  have hb : star (τ : ℂ) ≠ 0 := by simpa using ht
  have hw : (width N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos (width N)).ne'
  have hp : (period N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.pos (period N)).ne'
  have hns : ((Complex.normSq (τ : ℂ) : ℝ) : ℂ) = star (τ : ℂ) * τ := by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  unfold sFactor TernaryThetaRectangularVectorPoisson.normalizedSFactor
  rw [mul_pow, mul_pow, mul_pow, hv', hf, hn', hns]
  field_simp

/-- A continuous square root of `κ · τ^m` on `ℍ` is `c · τ^{m/2}`. -/
lemma exists_const_mul_cpow (s : ℍ → ℂ) (hc : Continuous s) (k : ℝ) (m : ℤ) (hk : 2 * k = m)
    (κ : ℂ) (hκ : κ ≠ 0) (hs : ∀ τ : ℍ, s τ ^ 2 = κ * (τ : ℂ) ^ m) :
    ∃ c : ℂ, ∀ τ : ℍ, s τ = c * (τ : ℂ) ^ (k : ℂ) := by
  have hne : ∀ τ : ℍ, (τ : ℂ) ^ (k : ℂ) ≠ 0 := fun τ => by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [τ.ne_zero]
  have hsqk : ∀ τ : ℍ, ((τ : ℂ) ^ (k : ℂ)) ^ 2 = (τ : ℂ) ^ m := by
    intro τ
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_intCast]
    congr 1
    have : ((2 : ℕ) : ℂ) * (k : ℂ) = ((2 * k : ℝ) : ℂ) := by push_cast; ring
    rw [this, hk]; simp
  set g : ℍ → ℂ := fun τ => s τ / (τ : ℂ) ^ (k : ℂ) with hg
  have hgsq : ∀ τ, g τ ^ 2 = κ := by
    intro τ
    have := hne τ
    have h2 : ((τ : ℂ) ^ m) ≠ 0 := zpow_ne_zero _ τ.ne_zero
    simp only [hg, div_pow, hs, hsqk]
    field_simp
  have hgc : Continuous g := by
    refine hc.div ?_ hne
    refine Continuous.cpow UpperHalfPlane.continuous_coe continuous_const (fun τ => ?_)
    exact Complex.mem_slitPlane_iff.mpr (Or.inr τ.im_pos.ne')
  have hconv : IsPreconnected {y : ℂ | 0 < y.im} := (convex_halfSpace_im_gt 0).isPreconnected
  let G : ℂ → ℂ := fun y => if h : 0 < y.im then g ⟨y, h⟩ else 0
  have hG : ContinuousOn G {y : ℂ | 0 < y.im} := by
    rw [continuousOn_iff_continuous_restrict]
    have : Set.domRestrict {y : ℂ | 0 < y.im} G = fun y => g ⟨y.1, y.2⟩ := by
      funext y; simp only [G, Set.domRestrict_apply]; exact dif_pos y.2
    rw [this]
    exact hgc.comp (UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr continuous_subtype_val)
  let τ0 : ℍ := ⟨Complex.I, by simp⟩
  have hdisc : IsDiscrete ({g τ0, -g τ0} : Set ℂ) := (Set.toFinite _).isDiscrete
  have hmaps : Set.MapsTo G {y : ℂ | 0 < y.im} {g τ0, -g τ0} := by
    intro y hy
    have h1 : G y = g ⟨y, hy⟩ := by simp [G, show 0 < y.im from hy]
    rw [h1]
    have : g ⟨y, hy⟩ ^ 2 = g τ0 ^ 2 := by rw [hgsq, hgsq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨g τ0, fun τ => ?_⟩
  have h := hconv.constant_of_mapsTo hdisc hG hmaps (x := τ) (y := τ0) τ.im_pos (by simp [τ0])
  have e1 : G τ = g τ := by simp [G, τ.im_pos]
  have e0 : G τ0 = g τ0 := by simp [G, τ0]
  rw [e1, e0] at h
  rw [← h]
  simp only [hg]
  field_simp [hne τ]

/-- **The multiplier is a constant multiple of `τ^{±1/2}`.** -/
theorem exists_multiplier_cpow (b : Bool) :
    ∃ c : ℂ, ∀ τ : ℍ, sFactor N b τ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) =
      c * (τ : ℂ) ^ (((if b then -1 / 2 else 1 / 2 : ℝ)) : ℂ) := by
  cases b
  · refine exists_const_mul_cpow (fun τ => sFactor N false τ *
      (TernaryThetaAffineSourceUnitary.normalizer N : ℂ))
      ((continuous_sFactor N false).mul continuous_const) (1 / 2) 1 (by norm_num) (-Complex.I)
      (by simp) (fun τ => ?_)
    simpa using sFactor_even_sq N τ
  · refine exists_const_mul_cpow (fun τ => sFactor N true τ *
      (TernaryThetaAffineSourceUnitary.normalizer N : ℂ))
      ((continuous_sFactor N true).mul continuous_const) (-1 / 2) (-1) (by norm_num) (-Complex.I)
      (by simp) (fun τ => ?_)
    simpa [zpow_neg] using sFactor_odd_sq N τ

end DirichletWeylBound.POS.Equiv
