module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryRemainder
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory
open scoped FourierTransform
namespace DirichletWeylBound.TriplePhaseStationaryNormalization
open TriplePhaseStationaryGaussian TriplePhaseStationaryQuadratic TriplePhaseStationaryMoment TriplePhaseStationaryRemainder
open TriplePhaseStationaryMap (quadratic)

lemma ratio {X : ℝ} (hX : 0<X) : 2*Real.pi/(4*Real.pi*X)=(2*X)⁻¹ := by
  field_simp [Real.pi_ne_zero,hX.ne']
  ring

lemma gaussian_coefficient {X : ℝ} (hX : 0<X) :
    (Real.sqrt (2*Real.pi/(4*Real.pi*X)))^3=(2*X)^(-3/2 : ℝ) := by
  rw [ratio hX,Real.sqrt_inv,inv_pow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (by positivity) (1/2 : ℝ) 3,← Real.rpow_neg (by positivity)]
  norm_num

lemma remainder_coefficient {X : ℝ} (hX : 0<X) :
    (Real.sqrt (2*Real.pi/(4*Real.pi*X)))^3*(2*Real.pi^2/(4*Real.pi*X))=
      ((2 : ℝ)^(-3/2 : ℝ)*(Real.pi/2))*X^(-5/2 : ℝ) := by
  rw [gaussian_coefficient hX,Real.mul_rpow (by norm_num) hX.le]
  have he : 2*Real.pi^2/(4*Real.pi*X)=(Real.pi/2)*X^(-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    field_simp [Real.pi_ne_zero,hX.ne']
    ring
  rw [he]
  calc
    _ = ((2 : ℝ)^(-3/2 : ℝ)*(Real.pi/2))*(X^(-3/2 : ℝ)*X^(-1 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hX];norm_num

lemma two_coefficient : (2 : ℝ)^(-3/2 : ℝ)*4=Real.sqrt 2 := by
  rw [show (-3/2 : ℝ)=1/2-2 by norm_num,Real.rpow_sub (by norm_num),← Real.sqrt_eq_rpow]
  norm_num

lemma jacobian_zero {a : Fin 3 → ℝ} (ha : ∀ i, 0<a i) :
    TriplePhaseStationaryJacobian.jacobian a 0=4*Real.sqrt (a 0*a 1*a 2) := by
  rw [TriplePhaseStationaryJacobian.jacobian,TriplePhaseStationaryCalculus.root0_zero ha,
    mul_assoc,← Real.sqrt_mul (ha 0).le]
  congr 2
  ring

/-- The exact Gaussian coefficient times the actual chart Jacobian equals the Hessian normalization. -/
lemma main_coefficient {X : ℝ} (hX : 0<X) {a : Fin 3 → ℝ} (ha : ∀ i, 0<a i) :
    (2*X)^(-3/2 : ℝ)*TriplePhaseStationaryJacobian.jacobian a 0=
      X^(-3/2 : ℝ)*Real.sqrt (2*(a 0*a 1*a 2)) := by
  rw [jacobian_zero ha,Real.mul_rpow (by norm_num) hX.le]
  calc
    _ = X^(-3/2 : ℝ)*((2 : ℝ)^(-3/2 : ℝ)*4)*Real.sqrt (a 0*a 1*a 2) := by ring
    _ = _ := by rw [two_coefficient,mul_assoc,← Real.sqrt_mul (by norm_num : (0 : ℝ)≤2)]

/-- Quantitative normalized quadratic stationary phase using six actual spatial derivative masses. -/
theorem exists_quadratic_bound : ∃ C : ℝ, 0<C ∧
    ∀ (s X : ℝ), s^2=1 → 0<X → ∀ (H : SchwartzMap Vector ℂ) (B : ℝ), 0≤B →
      (∀ i≤6, derivativeMass H i≤B) →
      ‖(∫ u : Vector, H u*Complex.exp (I*((2*Real.pi*X*quadratic s u : ℝ) : ℂ)))-
        (((2*X)^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4)*H 0‖≤C*B*X^(-5/2 : ℝ) := by
  obtain ⟨D,hD,hDb⟩ := exists_secondMoment_bound
  let K : ℝ := (2 : ℝ)^(-3/2 : ℝ)*(Real.pi/2)
  refine ⟨K*D,by dsimp [K];positivity,?_⟩
  intro s X hs hX H B hB hb
  have hr := stationary_remainder hs (show 0<4*Real.pi*X by positivity) H
  have hphase (u : Vector) : spatialPhase s (4*Real.pi*X) u=
      Complex.exp (I*((2*Real.pi*X*quadratic s u : ℝ) : ℂ)) := by
    unfold spatialPhase
    congr 1
    push_cast
    ring
  have hc : (Real.sqrt (2*Real.pi/(4*Real.pi*X)) : ℂ)^3=(((2*X)^(-3/2 : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast gaussian_coefficient hX
  simp_rw [hphase] at hr
  rw [hc,remainder_coefficient hX] at hr
  apply hr.trans
  calc
    _ ≤ K*X^(-5/2 : ℝ)*(D*B) := mul_le_mul_of_nonneg_left (hDb H B hB hb) (by dsimp [K];positivity)
    _ = _ := by ring

end DirichletWeylBound.TriplePhaseStationaryNormalization
