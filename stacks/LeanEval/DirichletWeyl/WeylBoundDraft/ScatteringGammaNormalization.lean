module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ScatteringGammaNormalization
open Complex

lemma cosine_reflection (s : ℂ) (hc : cos ((Real.pi:ℂ)*s)≠0) :
    Gamma (s+1/2)*Gamma (1/2-s)*cos ((Real.pi:ℂ)*s)=(Real.pi:ℂ) := by
  have h := Gamma_mul_Gamma_one_sub (s+1/2)
  rw [show 1-(s+1/2)=1/2-s by ring,
    show (Real.pi:ℂ)*(s+1/2)=(Real.pi:ℂ)*s+(Real.pi:ℂ)/2 by ring,
    Complex.sin_add_pi_div_two] at h
  rw [h,div_mul_cancel₀ _ hc]

lemma power_balance (s : ℂ) :
    (2*Real.pi:ℂ)^(-(2*s))*2/(2:ℂ)^(1-2*s)*(Real.pi:ℂ)=(Real.pi:ℂ)^(1-2*s) := by
  have h2 : (2:ℂ)^(-(2*s))≠0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he2 : (2:ℂ)^(1-2*s)=2*(2:ℂ)^(-(2*s)) := by
    rw [sub_eq_add_neg,Complex.cpow_add _ _ (by norm_num),Complex.cpow_one]
  have hep : (Real.pi:ℂ)^(1-2*s)=(Real.pi:ℂ)*(Real.pi:ℂ)^(-(2*s)) := by
    rw [sub_eq_add_neg,Complex.cpow_add _ _ hp,Complex.cpow_one]
  have hm : (2*Real.pi:ℂ)^(-(2*s))=(2:ℂ)^(-(2*s))*(Real.pi:ℂ)^(-(2*s)) := by
    simpa only [Complex.ofReal_ofNat] using
      (Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ)≤2) Real.pi_pos.le (-(2*s)))
  rw [hm,he2,hep]
  field_simp

/-- The exact archimedean factor converting the even periodic L-equation into the binary theta
functional equation. The true cosine-zero exceptions are retained. -/
lemma gamma_factor (s : ℂ) (hc : cos ((Real.pi:ℂ)*s)≠0) :
    (Real.sqrt Real.pi:ℂ)*Gamma (1/2-s)*(2*Real.pi:ℂ)^(-(2*s))*Gamma (2*s)*
      (exp (Real.pi*I*(2*s)/2)+exp (-Real.pi*I*(2*s)/2))=
      (Real.pi:ℂ)^(1-2*s)*Gamma s := by
  have hsqrt : (Real.sqrt Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : (2:ℂ)^(1-2*s)≠0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have hg : Gamma (2*s)=Gamma s*Gamma (s+1/2)/((2:ℂ)^(1-2*s)*(Real.sqrt Real.pi:ℂ)) := by
    apply (eq_div_iff (mul_ne_zero h2 hsqrt)).mpr
    simpa only [mul_assoc] using (Gamma_mul_Gamma_add_half s).symm
  have he : exp (Real.pi*I*(2*s)/2)+exp (-Real.pi*I*(2*s)/2)=2*cos ((Real.pi:ℂ)*s) := by
    rw [Complex.two_cos]
    congr 1 <;> congr 1 <;> ring
  rw [hg,he]
  calc
    _=((2*Real.pi:ℂ)^(-(2*s))*2/(2:ℂ)^(1-2*s))*Gamma s*
        (Gamma (s+1/2)*Gamma (1/2-s)*cos ((Real.pi:ℂ)*s)) := by field_simp
    _=((2*Real.pi:ℂ)^(-(2*s))*2/(2:ℂ)^(1-2*s)*(Real.pi:ℂ))*Gamma s := by
      rw [cosine_reflection s hc]
      ring
    _=_ := by rw [power_balance]

lemma critical_cos_ne_zero {t : ℝ} (ht : t≠0) :
    cos ((Real.pi:ℂ)*((1/2:ℂ)+I*t))≠0 := by
  intro h
  obtain ⟨k,hk⟩ := Complex.cos_eq_zero_iff.mp h
  have hi := congrArg Complex.im hk
  norm_num at hi
  exact ht hi

end DirichletWeylBound.ScatteringGammaNormalization
