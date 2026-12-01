module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaImaginaryNorm
public import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompletedZetaScattering
open Complex
open scoped ComplexConjugate

lemma zeta_conj {s : ℂ} (hs : s≠1) : riemannZeta (conj s)=conj (riemannZeta s) := by
  have hc : conj s≠1 := by intro h; apply hs; simpa using congrArg (starRingEnd ℂ) h
  simpa only [inv_one,DirichletCharacter.LFunction_modOne_eq,conj_conj] using
    LFunction_inv_eq_conj (1:DirichletCharacter ℂ 1) hc

lemma gammaReal_imaginary_ne_zero {t : ℝ} (ht : t≠0) : Gammaℝ (2*I*(t:ℂ))≠0 := by
  intro hz
  obtain ⟨n,hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hz
  have h := congrArg Complex.im hn
  simp at h
  exact ht (by linarith)

lemma completed_eq_product {s : ℂ} (hs : s≠0) (hg : Gammaℝ s≠0) :
    completedRiemannZeta s=Gammaℝ s*riemannZeta s := by
  rw [riemannZeta_def_of_ne_zero hs,mul_div_cancel₀ _ hg]

lemma critical_functional_equation {t : ℝ} (ht : t≠0) :
    Gammaℝ (2*I*(t:ℂ))*riemannZeta (2*I*(t:ℂ))=
      conj (Gammaℝ (1+2*I*(t:ℂ))*riemannZeta (1+2*I*(t:ℂ))) := by
  have hz0 : 2*I*(t:ℂ)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (ofReal_ne_zero.mpr ht)
  have hp : (1+2*I*(t:ℂ)).re=1 := by simp
  have hm : (1-2*I*(t:ℂ)).re=1 := by simp
  have hm0 : 1-2*I*(t:ℂ)≠0 := by intro h; have := congrArg Complex.re h; simp at this
  have hp1 : 1+2*I*(t:ℂ)≠1 := by intro h; have := congrArg Complex.im h; simp at this; exact ht (by linarith)
  have hc : 1-2*I*(t:ℂ)=conj (1+2*I*(t:ℂ)) := by
    simp only [map_add,map_mul,map_one,map_ofNat,conj_I,conj_ofReal]
    ring
  rw [← completed_eq_product hz0 (gammaReal_imaginary_ne_zero ht),
    ← completedRiemannZeta_one_sub (2*I*(t:ℂ)),
    completed_eq_product hm0 (Gammaℝ_ne_zero_of_re_pos (by rw [hm]; norm_num)),hc,
    gammaReal_conj,zeta_conj hp1,map_mul]

/-- The literal Gamma quotient at the critical line, including all pi powers. -/
lemma gamma_ratio (t : ℝ) :
    Gammaℝ (2*I*(t:ℂ))/Gammaℝ (1+2*I*(t:ℂ))=
      (Real.sqrt Real.pi:ℂ)*Gamma (I*(t:ℂ))/Gamma ((1/2:ℂ)+I*(t:ℂ)) := by
  have hp : (Real.pi:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg : Gamma ((1/2:ℂ)+I*(t:ℂ))≠0 := Gamma_ne_zero_of_re_pos (by simp)
  have hsqrt : (Real.sqrt Real.pi:ℂ)=(Real.pi:ℂ)^(1/2:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  rw [Gammaℝ_def,Gammaℝ_def,show (2*I*(t:ℂ))/2=I*(t:ℂ) by ring,
    show (1+2*I*(t:ℂ))/2=(1/2:ℂ)+I*(t:ℂ) by ring,hsqrt]
  have he : -(2*I*(t:ℂ))/2=(1/2:ℂ)+(-(1+2*I*(t:ℂ))/2) := by ring
  rw [he,cpow_add _ _ hp]
  field_simp

/-- Exact imaginary-axis Gamma norm at either nonzero sign. -/
lemma gamma_imaginary_norm_sq {t : ℝ} (ht : t≠0) :
    ‖Gamma (I*(t:ℂ))‖^2=Real.pi/(t*Real.sinh (Real.pi*t)) := by
  rcases lt_or_gt_of_ne ht with hn | hp
  · have h := GammaImaginaryNorm.norm_sq_imaginary (neg_pos.mpr hn)
    have he : I*((-t:ℝ):ℂ)=conj (I*(t:ℂ)) := by simp
    rw [he,Gamma_conj,norm_conj] at h
    simpa only [mul_neg,Real.sinh_neg,neg_mul,neg_neg] using h
  · exact GammaImaginaryNorm.norm_sq_imaginary hp

/-- The exact Gamma norm ratio in the original critical scattering normalization. -/
lemma gamma_ratio_norm_sq {t : ℝ} (ht : t≠0) :
    ‖(Real.sqrt Real.pi:ℂ)*Gamma (I*(t:ℂ))/Gamma ((1/2:ℂ)+I*(t:ℂ))‖^2=
      Real.pi*Real.cosh (Real.pi*t)/(t*Real.sinh (Real.pi*t)) := by
  have hs : Real.sinh (Real.pi*t)≠0 := by
    intro h
    have hh := Real.sinh_eq_zero.mp h
    exact (mul_ne_zero Real.pi_ne_zero ht) hh
  rw [norm_div,norm_mul,div_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt Real.pi_pos.le,
    gamma_imaginary_norm_sq ht,GammaImaginaryNorm.norm_sq_half]
  field_simp [Real.pi_ne_zero]

/-- The full-level scattering scalar; all functions are their actual analytic continuations. -/
def base (t : ℝ) : ℂ :=
  ((Real.sqrt Real.pi:ℂ)*Gamma (I*(t:ℂ))/Gamma ((1/2:ℂ)+I*(t:ℂ)))*
    riemannZeta (2*I*(t:ℂ))/riemannZeta (1+2*I*(t:ℂ))

lemma base_eq_completed_ratio (t : ℝ) : base t=
    (Gammaℝ (2*I*(t:ℂ))*riemannZeta (2*I*(t:ℂ)))/
      (Gammaℝ (1+2*I*(t:ℂ))*riemannZeta (1+2*I*(t:ℂ))) := by
  unfold base
  rw [←gamma_ratio]
  ring

lemma norm_base {t : ℝ} (ht : t≠0) : ‖base t‖=1 := by
  have hz : riemannZeta (1+2*I*(t:ℂ))≠0 := by
    apply riemannZeta_ne_zero_of_one_le_re (by simp)
  have hg : Gammaℝ (1+2*I*(t:ℂ))≠0 := Gammaℝ_ne_zero_of_re_pos (by simp)
  rw [base_eq_completed_ratio,critical_functional_equation ht,norm_div,norm_conj,
    div_self (norm_ne_zero_iff.mpr (mul_ne_zero hg hz))]

lemma base_conj {t : ℝ} (ht : t≠0) : base (-t)=conj (base t) := by
  have hi : I*((-t:ℝ):ℂ)=conj (I*(t:ℂ)) := by simp
  have hh : (1/2:ℂ)+I*((-t:ℝ):ℂ)=conj ((1/2:ℂ)+I*(t:ℂ)) := by
    simp only [map_add,map_div₀,map_one,map_ofNat,map_mul,conj_I,conj_ofReal,ofReal_neg]
    ring
  have hz : 2*I*((-t:ℝ):ℂ)=conj (2*I*(t:ℂ)) := by
    simp only [ofReal_neg,map_mul,map_ofNat,conj_I,conj_ofReal]
    ring
  have hl : 1+2*I*((-t:ℝ):ℂ)=conj (1+2*I*(t:ℂ)) := by rw [hz,map_add,map_one]
  have hz1 : 2*I*(t:ℂ)≠1 := by intro h; have := congrArg Complex.re h; simp at this
  have hl1 : 1+2*I*(t:ℂ)≠1 := by intro h; have := congrArg Complex.im h; simp at this; exact ht (by linarith)
  unfold base
  rw [hh,hi,hl,hz,Gamma_conj,Gamma_conj,zeta_conj hz1,zeta_conj hl1]
  simp only [map_mul,map_div₀,conj_ofReal]

end DirichletWeylBound.CompletedZetaScattering
