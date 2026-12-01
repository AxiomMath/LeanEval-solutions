module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernels
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedLifts
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineSourceUnitary
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteVectorPetersson

set_option maxSynthPendingDepth 3

/-!
# EQ-W: the Petersson density of two Weil-law vector functions is `SL₂(ℤ)`-invariant

(shared with the Hecke node.)  For `A, B : Residues → ℍ → ℂ` obeying the Weil law of
the projected
theta kernel (`TernaryThetaAffineProjectedKernels.{even,odd}_{S,T}`,
`…ProjectedLifts.{even,odd}_{S,T}`), the density
`weight b τ · Σ_r A_r(τ) conj B_r(τ)` is invariant under `τ ↦ τ + 1` and `τ ↦ -1/τ`; hence under
`SL₂(ℤ)`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
open TernaryThetaFourierInversion TernaryThetaCosetTranslation RapidPeterssonPairing

variable (N : ℕ) [NeZero N]

lemma norm_sq_cpow_half (w : ℂ) : ‖w ^ (1 / 2 : ℂ)‖ ^ 2 = ‖w‖ := by
  have : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
    rw [← Complex.cpow_nat_mul]; norm_num
  rw [← norm_pow, this]

lemma norm_coefficient (τ : ℍ) (i : Fin 3) : ‖TernaryThetaFourierIntegral.coefficient τ i‖ = 2 *
    Real.pi * ‖(τ : ℂ)‖ := by
  have h1 : ((τ.im : ℂ) - Complex.I * τ.re) = -Complex.I * (τ : ℂ) := by
    apply Complex.ext <;> simp
  have h2 : ((τ.im : ℂ) + Complex.I * τ.re) = Complex.I * star (τ : ℂ) := by
    apply Complex.ext <;> simp
  fin_cases i <;> simp [TernaryThetaFourierIntegral.coefficient, h1, h2, norm_mul, Real.pi_pos.le,
    abs_of_pos Real.pi_pos]

lemma norm_sq_factor (τ : ℍ) : ‖TernaryThetaFourierInversion.factor τ‖ ^ 2 = 1 / (2 * ‖(τ : ℂ)‖ ^
    3) := by
  have hρ : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.mpr τ.ne_zero
  have hπ := Real.pi_pos
  unfold TernaryThetaFourierInversion.factor
  rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  simp only [Fin.prod_univ_three]
  rw [norm_sq_cpow_half, norm_sq_cpow_half, norm_sq_cpow_half]
  simp only [norm_div, norm_coefficient, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  field_simp
  norm_num

lemma norm_inverted (τ : ℍ) : ‖(inverted τ : ℂ)‖ = ‖(τ : ℂ)‖⁻¹ := by
  simp [inverted_coe]

lemma im_inverted (τ : ℍ) : (inverted τ).im = τ.im / ‖(τ : ℂ)‖ ^ 2 := by
  have : (inverted τ : ℂ) = -(τ : ℂ)⁻¹ := inverted_coe τ
  show (inverted τ : ℂ).im = _
  rw [this, Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq]
  simp
  ring

/-- A norm-preserving linear map of `R → ℂ` preserves the Hermitian pairing `Σ U_r conj V_r`
(polarization). -/
theorem sum_mul_star_of_normSq {R : Type*} [Fintype R]
    (L : (R → ℂ) →ₗ[ℂ] (R → ℂ)) (hL : ∀ U, TernaryThetaAffineSourceUnitary.normSq (L U) =
      TernaryThetaAffineSourceUnitary.normSq U) (U V : R → ℂ) :
    ∑ r, L U r * star (L V r) = ∑ r, U r * star (V r) := by
  let e := (WithLp.linearEquiv 2 ℂ (R → ℂ))
  let f : EuclideanSpace ℂ R →ₗ[ℂ] EuclideanSpace ℂ R := e.symm.toLinearMap ∘ₗ L ∘ₗ e.toLinearMap
  have hf : ∀ x, ‖f x‖ = ‖x‖ := by
    intro x
    have h1 : ∀ y : EuclideanSpace ℂ R, ‖y‖ ^ 2 = TernaryThetaAffineSourceUnitary.normSq (e y) := by
      intro y
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    have := hL (e x)
    have h2 := h1 (f x)
    have h3 := h1 x
    have : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [h2, h3]
      exact hL (e x)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  have key := ((LinearMap.norm_map_iff_inner_map_map f).mp hf) (e.symm V) (e.symm U)
  simp only [PiLp.inner_apply] at key
  simpa [f, e, mul_comm] using key

/-- The `S`-multiplier of the parity-`b` projected kernel (`b = true` odd). -/
def sFactor (b : Bool) (τ : ℍ) : ℂ :=
  match b with
  | false => TernaryThetaRectangularEvenPoisson.normalizedSFactor (width N) (period N) τ
  | true => TernaryThetaRectangularVectorPoisson.normalizedSFactor (width N) (period N) τ

/-- **EQ-W (T).**  `T` is a diagonal unitary, so the density is invariant under `τ ↦ τ + 1`. -/
theorem density_translate (b : Bool) (A B : Residues (width N) (period N) → ℍ → ℂ) (τ : ℍ)
    (hA : ∀ r, A r (translate τ) = T N (fun s => A s τ) r)
    (hB : ∀ r, B r (translate τ) = T N (fun s => B s τ) r) :
    (weight b (translate τ) : ℂ) * ∑ r, A r (translate τ) * star (B r (translate τ)) =
      (weight b τ : ℂ) * ∑ r, A r τ * star (B r τ) := by
  have hw : weight b (translate τ) = weight b τ := by
    have : (translate τ).im = τ.im := by simp [translate]
    simp [weight, this]
  have h := sum_mul_star_of_normSq (T N) (TernaryThetaAffineSourceUnitary.T_normSq N) (fun s => A s
      τ) (fun s => B s τ)
  simp only [hA, hB, hw]
  rw [h]

lemma sqrt_im_inverted (τ : ℍ) : Real.sqrt (inverted τ).im = Real.sqrt τ.im / ‖(τ : ℂ)‖ := by
  have hρ : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.mpr τ.ne_zero
  rw [im_inverted, Real.sqrt_div τ.im_pos.le, Real.sqrt_sq hρ.le]

lemma rpow_three_halves_sq (x : ℝ) (hx : 0 ≤ x) : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- The modulus identity behind `density_inverted`: `weight (-1/τ) · |sFactor|² · ‖S‖² = weight τ`,
where `‖S‖² = normalizer²` is the squared operator norm of the unnormalised transform. -/
lemma weight_inverted_mul (b : Bool) (τ : ℍ) :
    weight b (inverted τ) * ‖sFactor N b τ‖ ^ 2 * TernaryThetaAffineSourceUnitary.normalizer N ^ 2 =
      weight b τ := by
  have hρ : 0 < ‖(τ : ℂ)‖ := norm_pos_iff.mpr τ.ne_zero
  have hi := τ.im_pos
  have hs := Real.sqrt_pos.mpr hi
  have hsq := Real.sq_sqrt hi.le
  have hn := TernaryThetaAffineSourceUnitary.normalizer_sq N
  have hfac := norm_sq_factor (inverted τ)
  rw [norm_inverted] at hfac
  have ha : (0 : ℝ) < width N := by exact_mod_cast NeZero.pos (width N)
  have hc : (0 : ℝ) < period N := by exact_mod_cast NeZero.pos (period N)
  cases b
  · simp only [sFactor, weight, Bool.false_eq_true, if_false,
      TernaryThetaRectangularEvenPoisson.normalizedSFactor,
      norm_mul, norm_div, norm_inv, mul_pow, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (inverted τ).im_pos.le, Complex.norm_natCast, hfac, sqrt_im_inverted, hn, hsq]
    try rw [im_inverted]
    field_simp
  · have hfs : ‖TernaryThetaRectangularVectorPoisson.normalizedSFactor (width N) (period N) τ‖ ^ 2 =
        ((inverted τ).im / τ.im) ^ 3 * ((width N : ℝ) * period N) ⁻¹ ^ 2 *
          (‖(τ : ℂ)‖ ^ 3 / 2 * ‖(τ : ℂ)‖ ^ 2) := by
      have h3 := rpow_three_halves_sq (inverted τ).im (inverted τ).im_pos.le
      have h4 := rpow_three_halves_sq τ.im hi.le
      have hp : 0 < τ.im ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hi _
      unfold TernaryThetaRectangularVectorPoisson.normalizedSFactor
      simp only [norm_mul, norm_div, norm_inv, mul_pow, div_pow, Complex.norm_real,
          Real.norm_eq_abs,
        sq_abs, Complex.norm_natCast, h3, h4, norm_sq_factor, norm_inverted, norm_star]
      field_simp
    simp only [sFactor, weight, if_true, hfs, hn, sqrt_im_inverted]
    try rw [im_inverted]
    field_simp

/-- **EQ-W (S).**  `S` is unitary on `fixed N` and `|sFactor|²` compensates the change of `weight`,
so the density
is invariant under `τ ↦ -1/τ`. -/
theorem density_inverted (b : Bool) (A B : Residues (width N) (period N) → ℍ → ℂ) (τ : ℍ)
    (hA : ∀ r, A r (inverted τ) = sFactor N b τ * S N (fun s => A s τ) r)
    (hB : ∀ r, B r (inverted τ) = sFactor N b τ * S N (fun s => B s τ) r)
    (hAf : (fun s => A s τ) ∈ fixed N) (hBf : (fun s => B s τ) ∈ fixed N) :
    (weight b (inverted τ) : ℂ) * ∑ r, A r (inverted τ) * star (B r (inverted τ)) =
      (weight b τ : ℂ) * ∑ r, A r τ * star (B r τ) := by
  have h := sum_mul_star_of_normSq (TernaryThetaAffineSourceUnitary.unitaryS N)
    (TernaryThetaAffineSourceUnitary.unitaryS_normSq N) (fun s => A s τ) (fun s => B s τ)
  have hS : ∀ U : Residues (width N) (period N) → ℂ, ∀ r, S N U r =
      (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) *
        TernaryThetaAffineSourceUnitary.unitaryS N U r := by
    intro U r
    have := TernaryThetaAffineSourceUnitary.normalizer_pos N
    simp [TernaryThetaAffineSourceUnitary.unitaryS, this.ne']
  have hk := weight_inverted_mul N b τ
  have hkC : (weight b (inverted τ) : ℂ) * ((‖sFactor N b τ‖ ^ 2 : ℝ) : ℂ) *
      ((TernaryThetaAffineSourceUnitary.normalizer N ^ 2 : ℝ) : ℂ) = (weight b τ : ℂ) := by
    exact_mod_cast hk
  simp only [hA, hB, hS, mul_assoc, star_mul', Complex.star_def]
  have e : ∀ r, (sFactor N b τ * ((TernaryThetaAffineSourceUnitary.normalizer N : ℂ) *
        TernaryThetaAffineSourceUnitary.unitaryS N (fun s => A s τ) r)) *
      ((starRingEnd ℂ) (sFactor N b τ) * ((starRingEnd ℂ)
          (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) *
        (starRingEnd ℂ) (TernaryThetaAffineSourceUnitary.unitaryS N (fun s => B s τ) r))) =
      ((‖sFactor N b τ‖ ^ 2 : ℝ) : ℂ) * ((TernaryThetaAffineSourceUnitary.normalizer N ^ 2 : ℝ) :
          ℂ) *
        (TernaryThetaAffineSourceUnitary.unitaryS N (fun s => A s τ) r *
          star (TernaryThetaAffineSourceUnitary.unitaryS N (fun s => B s τ) r)) := by
    intro r
    simp only [Complex.conj_ofReal, Complex.star_def]
    push_cast
    rw [← Complex.mul_conj' (sFactor N b τ)]
    ring
  simp only [mul_assoc] at e
  rw [Finset.sum_congr rfl (fun r _ => e r), ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Complex.star_def] at h ⊢
  rw [h, ← mul_assoc, ← mul_assoc, hkC]

end DirichletWeylBound.POS.Equiv
