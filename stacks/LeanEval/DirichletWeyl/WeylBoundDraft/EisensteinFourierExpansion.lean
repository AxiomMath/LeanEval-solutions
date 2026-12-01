module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinNonzeroFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKFourierDecay
public import Mathlib.Analysis.Fourier.AddCircle

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinFourierExpansion

open MeasureTheory Complex NonholomorphicEisenstein PoincareFourier EisensteinNonzeroFourier
open scoped Topology

/-- A uniform-in-frequency summable majorant for the actual modulus Dirichlet series. -/
theorem modulus_majorant {q : ℕ} [NeZero q] (s : ℂ) (hs : 1 < s.re) :
    Summable (fun r : ℕ+ => ((q*(r : ℕ) : ℕ) : ℝ)^(1-2*s.re)) := by
  have h := ((Real.summable_nat_rpow.mpr (by linarith : 1-2*s.re < -1)).comp_injective
    (show Function.Injective (fun r : ℕ+ => (r : ℕ)) from Subtype.val_injective)).mul_left
      ((q : ℝ)^(1-2*s.re))
  simpa only [Function.comp_def,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg q) (Nat.cast_nonneg _)] using h

theorem norm_modulus_sum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (n : ℤ) :
    ‖∑' r : ℕ+, modulusTerm χ s n r‖ ≤ ∑' r : ℕ+, ((q*(r : ℕ) : ℕ) : ℝ)^(1-2*s.re) := by
  calc
    _ ≤ ∑' r : ℕ+, ‖modulusTerm χ s n r‖ := norm_tsum_le_tsum_norm (summable_norm_modulusTerm χ hs n)
    _ ≤ _ := (summable_norm_modulusTerm χ hs n).tsum_le_tsum (norm_modulusTerm_le χ s n) (modulus_majorant s hs)

/-- Every nonzero coefficient has a polynomial-exponential frequency bound. -/
theorem coefficient_decay {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℤ, n ≠ 0 →
      ‖EisensteinNonzeroFourier.fourierCoefficient χ s n y hy‖ ≤
        D * |(n : ℝ)|^⌈s.re-1/2⌉₊ * Real.exp (-(Real.pi*y)*|(n : ℝ)|) := by
  obtain ⟨B,hB,hK⟩ := BesselKFourierDecay.norm_K_exp_decay
    (by positivity : 0 < 2*Real.pi*y) |(s-1/2).re|
  let M := ∑' r : ℕ+, ((q*(r : ℕ) : ℕ) : ℝ)^(1-2*s.re)
  have hM : 0 ≤ M := tsum_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
  let A := ‖2*(Real.pi : ℂ)^s/Gamma s‖ * ‖(Real.sqrt y : ℂ)‖
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨A*B*M,mul_nonneg (mul_nonneg hA hB) hM,?_⟩
  intro n hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hn1 : 1 ≤ |(n : ℝ)| := by
    have h : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast h
  have harg : 2*Real.pi*y ≤ 2*Real.pi*|(n : ℝ)| *y := by
    have h := mul_le_mul_of_nonneg_left hn1 (by positivity : 0 ≤ 2*Real.pi*y)
    nlinarith
  have hK' := hK (2*Real.pi*|(n : ℝ)| *y) harg (s-1/2) le_rfl
  rw [show -(2*Real.pi*|(n : ℝ)| *y)/2 = -(Real.pi*y)*|(n : ℝ)| by ring] at hK'
  have hnP : ‖((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2)‖ ≤ |(n : ℝ)|^⌈s.re-1/2⌉₊ := by
    rw [norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hnR)]
    rw [show (s-1/2).re = s.re-1/2 by simp]
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    simpa using Nat.le_ceil (s.re-1/2)
  rw [EisensteinNonzeroFourier.fourierCoefficient_nonzero χ hs hn y hy]
  simp only [norm_mul]
  have hS := norm_modulus_sum_le χ hs n
  calc
    _ ≤ ‖2*(Real.pi : ℂ)^s/Gamma s‖ * |(n : ℝ)|^⌈s.re-1/2⌉₊ *
        ‖(Real.sqrt y : ℂ)‖ * (B*Real.exp (-(Real.pi*y)*|(n : ℝ)|)) * M := by
      gcongr
    _ = _ := by dsimp only [A]; ring

/-- The actual signed coefficient sequence is absolutely summable. -/
theorem summable_norm_coefficients {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℤ => ‖EisensteinNonzeroFourier.fourierCoefficient χ s n y hy‖) := by
  obtain ⟨D,hD,hb⟩ := coefficient_decay χ hs y hy
  have h := ((BesselKFourierDecay.summable_int_pow_mul_exp ⌈s.re-1/2⌉₊
    (by positivity : 0 < Real.pi*y)).mul_left D).update 0
      ‖EisensteinNonzeroFourier.fourierCoefficient χ s 0 y hy‖
  apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [Function.update_of_ne hn]
    simpa only [mul_assoc] using hb n hn

/-- Translation automorphy gives genuine horizontal period one. -/
theorem periodic_eisenstein {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (y : ℝ) (hy : 0 < y) :
    Function.Periodic (fun x : ℝ => eisenstein χ s (point x y hy)) 1 := by
  intro x
  have h := eisenstein_smul χ s (KloostermanCosets.translationGamma0 q 1) (point x y hy)
  rw [KloostermanCosets.nebentypus_translation,one_mul] at h
  have hp : (KloostermanCosets.translationGamma0 q 1).val • point x y hy = point (x+1) y hy := by
    change KloostermanCosets.translation 1 • point x y hy = _
    rw [KloostermanCosets.translation_eq_T_zpow,UpperHalfPlane.modular_T_zpow_smul]
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [point,add_comm]
  rwa [hp] at h

/-- The actual horizontal slice descends to a continuous function on the unit circle. -/
def circleFunction {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) : C(UnitAddCircle,ℂ) :=
  ⟨(periodic_eisenstein χ s y hy).lift,
    continuous_coinduced_dom.mpr ((continuous_eisenstein χ hs).comp (continuous_point y hy))⟩

theorem circleFunction_coe {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) (x : ℝ) :
    circleFunction χ hs y hy (x : UnitAddCircle) = eisenstein χ s (point x y hy) := rfl

theorem fourier_coe_phase (n : ℤ) (x : ℝ) :
    fourier n (x : UnitAddCircle) = phase ((n : ℝ)*x) := by
  rw [fourier_coe_apply]
  unfold phase
  push_cast
  simp only [div_one]
  congr 1
  ring

/-- Mathlib's normalized circle coefficient is exactly the frozen actual interval integral. -/
theorem circle_fourierCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) (n : ℤ) :
    fourierCoeff (circleFunction χ hs y hy) n = EisensteinNonzeroFourier.fourierCoefficient χ s n y hy := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0]
  simp only [zero_add,div_self (one_ne_zero : (1 : ℝ) ≠ 0),one_smul]
  unfold EisensteinNonzeroFourier.fourierCoefficient
  congr 1
  funext x
  rw [fourier_coe_phase,circleFunction_coe]
  simp only [smul_eq_mul,Int.cast_neg]
  ring

/-- Fourier inversion identifies the absolutely convergent series with the actual function. -/
theorem hasSum_fourier_expansion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) (x : ℝ) :
    HasSum (fun n : ℤ => EisensteinNonzeroFourier.fourierCoefficient χ s n y hy * phase ((n : ℝ)*x))
      (eisenstein χ s (point x y hy)) := by
  have h : Summable (fourierCoeff (circleFunction χ hs y hy)) := by
    change Summable (fun n => fourierCoeff (circleFunction χ hs y hy) n)
    simp_rw [circle_fourierCoeff]
    exact (summable_norm_coefficients χ hs y hy).of_norm
  have h' := has_pointwise_sum_fourier_series_of_summable h (x : UnitAddCircle)
  simpa only [circle_fourierCoeff,fourier_coe_phase,circleFunction_coe,smul_eq_mul] using h'

theorem eisenstein_eq_tsum_fourier {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) (x : ℝ) :
    eisenstein χ s (point x y hy) =
      ∑' n : ℤ, EisensteinNonzeroFourier.fourierCoefficient χ s n y hy * phase ((n : ℝ)*x) :=
  (hasSum_fourier_expansion χ hs y hy x).tsum_eq.symm

/-- The Fourier sums converge uniformly over the entire horizontal line. -/
theorem uniform_fourier_expansion {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    TendstoUniformly (fun F : Finset ℤ => fun x : ℝ =>
      ∑ n ∈ F, EisensteinNonzeroFourier.fourierCoefficient χ s n y hy * phase ((n : ℝ)*x))
      (fun x : ℝ => eisenstein χ s (point x y hy)) Filter.atTop := by
  have h := tendstoUniformly_tsum (summable_norm_coefficients χ hs y hy)
    (f := fun n : ℤ => fun x : ℝ => EisensteinNonzeroFourier.fourierCoefficient χ s n y hy * phase ((n : ℝ)*x))
    (fun n x => by simp [norm_phase])
  simpa only [← eisenstein_eq_tsum_fourier χ hs y hy] using h

/-- Explicit Gamma/Bessel coefficients, retaining the output-first twisted Kloosterman series. -/
def explicitCoefficient {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  if n = 0 then (y : ℂ)^s +
    ((Real.sqrt Real.pi : ℂ)*Gamma (s-1/2)/Gamma s)*(y : ℂ)^(1-s)*∑' r : ℕ+, modulusTerm χ s 0 r
  else (2*(Real.pi : ℂ)^s/Gamma s)*((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2)*(Real.sqrt y : ℂ)*
    BesselK.K (s-1/2) (2*Real.pi*|(n : ℝ)| * y)*∑' r : ℕ+, modulusTerm χ s n r

theorem explicitCoefficient_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (n : ℤ) (y : ℝ) (hy : 0 < y) :
    explicitCoefficient χ s n y = EisensteinNonzeroFourier.fourierCoefficient χ s n y hy :=
  (EisensteinNonzeroFourier.fourierCoefficient_formula χ hs n y hy).symm

theorem summable_norm_explicitCoefficient {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℤ => ‖explicitCoefficient χ s n y‖) := by
  simpa only [explicitCoefficient_eq χ hs _ y hy] using summable_norm_coefficients χ hs y hy

/-- Genuine reconstruction with the literal established Gamma and Bessel coefficients. -/
theorem eisenstein_eq_explicit_fourier {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) (x : ℝ) :
    eisenstein χ s (point x y hy) = ∑' n : ℤ, explicitCoefficient χ s n y * phase ((n : ℝ)*x) := by
  simp only [explicitCoefficient_eq χ hs _ y hy]
  exact eisenstein_eq_tsum_fourier χ hs y hy x

theorem uniform_explicit_fourier {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (y : ℝ) (hy : 0 < y) :
    TendstoUniformly (fun F : Finset ℤ => fun x : ℝ =>
      ∑ n ∈ F, explicitCoefficient χ s n y * phase ((n : ℝ)*x))
      (fun x : ℝ => eisenstein χ s (point x y hy)) Filter.atTop := by
  simp only [explicitCoefficient_eq χ hs _ y hy]
  exact uniform_fourier_expansion χ hs y hy

end DirichletWeylBound.EisensteinFourierExpansion
