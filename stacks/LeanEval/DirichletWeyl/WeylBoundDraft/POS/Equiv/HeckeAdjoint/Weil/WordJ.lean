module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Words
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.MultiplierSquare

set_option maxSynthPendingDepth 3

/-!
# Phase leaf L2: `sFactor` as a `cpow`, closed form of `wordJ` (BLUEPRINT-POS-PHASE §4, L2)

* `sFactor_cpow_even/odd`: `sFactor N b τ * normalizer N = cb b * τ ^ (±1/2)` with
  `cb false = e^{-iπ/4}`, `cb true = e^{3iπ/4}`.
* `tauList w σ`: the points `τ_j = (suffix after the j-th S) • σ`.
* `wordJ_cpow`, `prod_tauList`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
open UpperHalfPlane TernaryThetaFourierInversion TernaryThetaAffineCoordinates
open scoped MatrixGroups

namespace Weil

variable {N : ℕ} [NeZero N]

lemma inverted_I : inverted UpperHalfPlane.I = UpperHalfPlane.I := by
  ext; simp [inverted_coe]

lemma factor_I_pos : ∃ r : ℝ, 0 < r ∧ factor UpperHalfPlane.I = r := by
  have h : ∀ i : Fin 3, ((Real.pi : ℂ) / TernaryThetaFourierIntegral.coefficient UpperHalfPlane.I i)
      ^ (1 / 2 : ℂ)
      = (((1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    intro i
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (Real.pi : ℂ) / TernaryThetaFourierIntegral.coefficient UpperHalfPlane.I i = ((1 /
        2 : ℝ) : ℂ) := by
      fin_cases i <;> simp [TernaryThetaFourierIntegral.coefficient] <;> field_simp
    rw [this, Complex.ofReal_cpow (by norm_num)]
    push_cast; rfl
  refine ⟨2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 3, by positivity, ?_⟩
  unfold factor
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast; ring

private lemma real_sq_eq_one {t : ℝ} (ht : 0 < t) (h : (t : ℂ) ^ 2 = 1) : t = 1 := by
  have : t ^ 2 = 1 := by exact_mod_cast h
  nlinarith

lemma sFactor_even_I : sFactor N false UpperHalfPlane.I *
    (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) = 1 := by
  obtain ⟨r, hr, hf⟩ := factor_I_pos
  have hpos : 0 < (width N : ℝ) * period N := by
    have := NeZero.pos (width N); have := NeZero.pos (period N); positivity
  have e : sFactor N false UpperHalfPlane.I * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) =
      ((r * ((width N : ℝ) * period N)⁻¹ * TernaryThetaAffineSourceUnitary.normalizer N : ℝ) : ℂ)
          := by
    unfold sFactor TernaryThetaRectangularEvenPoisson.normalizedSFactor
    rw [inverted_I, hf]
    have : (Real.sqrt (UpperHalfPlane.I).im : ℂ) ≠ 0 := by simp
    rw [div_self this]
    push_cast; ring
  rw [e]
  have hpos2 : 0 < r * ((width N : ℝ) * period N)⁻¹ * TernaryThetaAffineSourceUnitary.normalizer N
      := by
    have := TernaryThetaAffineSourceUnitary.normalizer_pos N
    positivity
  have h2 := sFactor_even_sq N UpperHalfPlane.I
  rw [e] at h2
  have : (UpperHalfPlane.I : ℂ) = Complex.I := rfl
  rw [this] at h2
  have := real_sq_eq_one hpos2 (by simpa using h2)
  rw [this]; simp

lemma sFactor_odd_I : sFactor N true UpperHalfPlane.I * (TernaryThetaAffineSourceUnitary.normalizer
    N : ℂ) = Complex.I := by
  obtain ⟨r, hr, hf⟩ := factor_I_pos
  have e : sFactor N true UpperHalfPlane.I * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) =
      Complex.I * ((r * ((width N : ℝ) * period N)⁻¹ * TernaryThetaAffineSourceUnitary.normalizer N
          : ℝ) : ℂ) := by
    unfold sFactor TernaryThetaRectangularVectorPoisson.normalizedSFactor
    rw [inverted_I, hf]
    have : ((UpperHalfPlane.I.im ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := by simp
    rw [div_self this]
    have hI : star ((UpperHalfPlane.I : ℍ) : ℂ) = -Complex.I := by simp [UpperHalfPlane.coe_I]
    rw [hI]
    push_cast
    field_simp
    simp
    ring
  rw [e]
  have hpos2 : 0 < r * ((width N : ℝ) * period N)⁻¹ * TernaryThetaAffineSourceUnitary.normalizer N
      := by
    have := TernaryThetaAffineSourceUnitary.normalizer_pos N
    have := NeZero.pos (width N); have := NeZero.pos (period N)
    positivity
  have h2 := sFactor_odd_sq N UpperHalfPlane.I
  rw [e] at h2
  have hI : (UpperHalfPlane.I : ℂ) = Complex.I := rfl
  rw [hI] at h2
  have h3 : ((r * ((width N : ℝ) * period N)⁻¹ * TernaryThetaAffineSourceUnitary.normalizer N : ℝ) :
      ℂ) ^ 2 = 1 := by
    have : (Complex.I * ((r * ((width N : ℝ) * period N)⁻¹ *
        TernaryThetaAffineSourceUnitary.normalizer N : ℝ) : ℂ)) ^ 2
      = -((r * ((width N : ℝ) * period N)⁻¹ * TernaryThetaAffineSourceUnitary.normalizer N : ℝ) : ℂ)
          ^ 2 := by
      rw [mul_pow]; simp
    rw [this] at h2
    simpa using h2
  rw [real_sq_eq_one hpos2 h3]; simp

open Complex in
/-- Constant of the `S`-multiplier: `e^{-iπ/4}` (even), `e^{3iπ/4}` (odd). -/
def cb (b : Bool) : ℂ := if b then Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I)
  else Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I)

private lemma I_cpow_half : (UpperHalfPlane.I : ℂ) ^ (1 / 2 : ℂ) = Complex.exp ((Real.pi / 4 : ℝ) *
    Complex.I) := by
  rw [show (UpperHalfPlane.I : ℂ) = Complex.I from rfl, Complex.cpow_def_of_ne_zero
      Complex.I_ne_zero, Complex.log_I]
  congr 1; push_cast; ring

private lemma I_cpow_neg_half : (UpperHalfPlane.I : ℂ) ^ (-1 / 2 : ℂ) = Complex.exp ((-(Real.pi /
    4) : ℝ) * Complex.I) := by
  rw [show (UpperHalfPlane.I : ℂ) = Complex.I from rfl, Complex.cpow_def_of_ne_zero
      Complex.I_ne_zero, Complex.log_I]
  congr 1; push_cast; ring

/-- `sFactor` (even) as a `cpow`. -/
lemma sFactor_cpow_even (τ : ℍ) :
    sFactor N false τ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) =
      Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) * (τ : ℂ) ^ (1 / 2 : ℂ) := by
  obtain ⟨c, hc⟩ := exists_multiplier_cpow N false
  have h := hc UpperHalfPlane.I
  rw [sFactor_even_I] at h
  have h' : (1 : ℂ) = c * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
    rw [h]; congr 2; rw [← I_cpow_half]; push_cast; rfl
  have hc' : c = Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) := by
    have : Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) * Complex.exp ((Real.pi / 4 : ℝ) *
        Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    calc c = c * (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * Complex.exp ((-(Real.pi / 4) : ℝ) *
        Complex.I)) := by
          rw [← Complex.exp_add]; simp
      _ = _ := by rw [← mul_assoc, ← h']; ring
  rw [hc τ, hc']; push_cast; rfl

/-- `sFactor` (odd) as a `cpow`. -/
lemma sFactor_cpow_odd (τ : ℍ) :
    sFactor N true τ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) =
      Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I) * (τ : ℂ) ^ (-1 / 2 : ℂ) := by
  obtain ⟨c, hc⟩ := exists_multiplier_cpow N true
  have h := hc UpperHalfPlane.I
  rw [sFactor_odd_I] at h
  have hq : (UpperHalfPlane.I : ℂ) ^ (((if true then -1 / 2 else 1 / 2 : ℝ)) : ℂ) =
      Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) := by
    rw [← I_cpow_neg_half]; simp
  rw [hq] at h
  have hc' : c = Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I) := by
    have e1 : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * Complex.exp ((-(Real.pi / 4) : ℝ) *
        Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    have e2 : Complex.I = Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) := by
      rw [Complex.exp_mul_I]; simp
    have e3 : Complex.I * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) =
        Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I) := by
      rw [show Complex.exp ((3 * Real.pi / 4 : ℝ) * Complex.I) = Complex.exp ((Real.pi / 2 : ℝ) *
          Complex.I) *
        Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) by rw [← Complex.exp_add]; congr 1; push_cast;
                                                         ring, ← e2]
    calc c = c * Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) * Complex.exp ((Real.pi / 4 : ℝ) *
        Complex.I) := by
          rw [mul_assoc, mul_comm (Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I)), e1]; ring
      _ = _ := by rw [← h, e3]
  rw [hc τ, hc']; simp only [↓reduceIte]; push_cast; rfl

/-- The points `τ_j = (suffix after the `j`-th `S`) • σ` for the `S`-letters of the word. -/
def tauList : List Letter → ℍ → List ℍ
  | [], _ => []
  | .sL :: w, σ => (wordMat w • σ) :: tauList w σ
  | _ :: w, σ => tauList w σ

/-- The exponent `±1/2` of the multiplier. -/
def expB (b : Bool) : ℂ := if b then -1 / 2 else 1 / 2

lemma sFactor_cpow (b : Bool) (τ : ℍ) :
    sFactor N b τ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) = cb b *
        (τ : ℂ) ^ expB b := by
  cases b
  · simpa [cb, expB] using sFactor_cpow_even (N := N) τ
  · simpa [cb, expB] using sFactor_cpow_odd (N := N) τ

/-- **Closed form of `wordJ`**. -/
lemma wordJ_cpow (b : Bool) (w : List Letter) (σ : ℍ) :
    wordJ N b w σ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^ (w.count Letter.sL) =
      cb b ^ (w.count Letter.sL) * (((tauList w σ).map fun τ : ℍ => (τ : ℂ) ^ expB b)).prod := by
  induction w with
  | nil => simp [wordJ, tauList]
  | cons l w ih =>
    rcases l with _ | _ | _
    · simp only [wordJ, Letter.J, tauList, List.count_cons_self, List.map_cons, List.prod_cons,
        pow_succ]
      have h1 := sFactor_cpow (N := N) b (wordMat w • σ)
      calc _ = (sFactor N b (wordMat w • σ) * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ)) *
            (wordJ N b w σ * (TernaryThetaAffineSourceUnitary.normalizer N : ℂ) ^ (w.count
                Letter.sL)) := by ring
        _ = _ := by rw [h1, ih]; ring
    · simpa [wordJ, Letter.J, tauList] using ih
    · simpa [wordJ, Letter.J, tauList] using ih

lemma smul_mul_denom (g : SL(2, ℤ)) (σ : ℍ) :
    ((g • σ : ℍ) : ℂ) * ((g 1 0 : ℂ) * σ + (g 1 1 : ℂ)) = (g 0 0 : ℂ) * σ + (g 0 1 : ℂ) := by
  have hd : ((g 1 0 : ℂ) * σ + (g 1 1 : ℂ)) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Fin.isValue, Complex.add_im, Complex.mul_im, Complex.intCast_re, coe_im,
        Complex.intCast_im, coe_re, zero_mul, add_zero, Complex.zero_im, mul_eq_zero,
        Int.cast_eq_zero] at him
    rcases him with h1 | h1
    · have h1' : g 1 0 = 0 := by exact_mod_cast h1
      have hre := congrArg Complex.re h0
      simp [h1'] at hre
      have := g.det_coe
      rw [Matrix.det_fin_two] at this
      simp [h1', hre] at this
    · exact σ.im_ne_zero h1
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  exact div_mul_cancel₀ _ hd

/-- The product of the `τ_j` is the denominator `c σ + d` of `g_w`. -/
lemma prod_tauList (w : List Letter) (σ : ℍ) :
    ((tauList w σ).map fun τ : ℍ => (τ : ℂ)).prod = (wordMat w 1 0 : ℂ) * σ +
        (wordMat w 1 1 : ℂ) := by
  induction w with
  | nil => simp [tauList, wordMat]
  | cons l w ih =>
    rcases l with _ | _ | _
    · simp only [tauList, List.map_cons, List.prod_cons, ih, wordMat, Letter.mat]
      rw [smul_mul_denom]
      simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, Matrix.mul_apply,
        Fin.sum_univ_two]
    · simp only [tauList, ih, wordMat, Letter.mat]
      simp
    · simp only [tauList, ih, wordMat, Letter.mat]
      simp

end Weil
end DirichletWeylBound.POS.Equiv
