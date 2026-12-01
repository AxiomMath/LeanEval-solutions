module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickePrefactorDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.ImprimitiveBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticFrickeDensity
open Complex EisensteinCriticalDomain FrickeEisensteinCoefficient EisensteinDensity

/-- Principal line-one denominators retain an arbitrarily small conductor loss.
The actual change-of-level Euler product is used away from its pole. -/
theorem principal_denominator (η : ℝ) (hη : 0<η) :
    ∃ D : ℝ, 0<D ∧ ∀ (q : ℕ) [NeZero q] (t : ℝ), t≠0 →
      ‖(1:DirichletCharacter ℂ q).LFunction (linePoint t)‖^2 ≤
        D*(q:ℝ)^η*‖riemannZeta (linePoint t)‖^2 := by
  obtain ⟨C,hC,hbound⟩ := exists_primeFactor_loss 2 (η/2) (by norm_num) (by positivity)
  refine ⟨C^2,by positivity,?_⟩
  intro q _ t ht
  have hl := ImprimitiveBound.norm_changeLevel_le (one_dvd q)
    (1:DirichletCharacter ℂ 1) (s := linePoint t) (by simp [linePoint])
    (.inr (linePoint_ne_one ht))
  simp only [map_one,DirichletCharacter.LFunction_modOne_eq] at hl
  have hb : ‖(1:DirichletCharacter ℂ q).LFunction (linePoint t)‖ ≤
      C*(q:ℝ)^(η/2)*‖riemannZeta (linePoint t)‖ :=
    hl.trans (mul_le_mul_of_nonneg_right (hbound q (NeZero.ne q)) (norm_nonneg _))
  have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
  rw [mul_pow,mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg q)] at hh
  have he : η/2*(2:ℕ)=η := by norm_num
  simpa only [he] using hh

/-- Quadratic cusp-zero lower normalization away from the central pole,
with the necessary regularizing weight and no primitivity or parity restriction. -/
theorem lower_bound (η : ℝ) (hη : 0<η) :
    ∃ c : ℝ, 0<c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ^2=1 →
      ∀ t : ℝ, t≠0 →
        c*(q:ℝ)^(-1:ℝ)*((q:ℝ)*(1+|t|))^(-η)*eisensteinWeight t ≤
          ‖prefactor χ (criticalPoint t)‖^2/Real.cosh (Real.pi*t) := by
  obtain ⟨D,hD,hden⟩ := principal_denominator η hη
  obtain ⟨cZ,hcZ,hZ⟩ := EisensteinDensity.density_lower_bound η hη
  refine ⟨4*cZ/D,by positivity,?_⟩
  intro q _ χ hχ t ht
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hH : 0<1+|t| := by positivity
  have hi : (χ⁻¹)^2=1 := by simp [inv_pow,hχ]
  have hline : linePoint t=1+2*I*(t:ℂ) := by unfold linePoint; push_cast; ring
  have hpos : 0<‖(1:DirichletCharacter ℂ q).LFunction (linePoint t)‖^2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    exact DirichletCharacter.LFunction_ne_zero_of_re_eq_one _ (by simp [linePoint])
      (.inr (linePoint_ne_one ht))
  rw [FrickePrefactorDensity.normalized_norm_sq,hi,←hline]
  calc
    _ = (4/(q:ℝ))/(D*(q:ℝ)^η)*
        (cZ*(1+|t|)^(-η)*eisensteinWeight t) := by
      rw [Real.rpow_neg_one,Real.mul_rpow hq.le hH.le,Real.rpow_neg hq.le]
      ring
    _ ≤ (4/(q:ℝ))/(D*(q:ℝ)^η)*(1/‖riemannZeta (linePoint t)‖^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [density_eq ht] using hZ t
    _ = (4/(q:ℝ))*(1/(D*(q:ℝ)^η*‖riemannZeta (linePoint t)‖^2)) := by ring
    _ ≤ (4/(q:ℝ))*(1/‖(1:DirichletCharacter ℂ q).LFunction (linePoint t)‖^2) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos (hden q t ht)) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.QuadraticFrickeDensity
