module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselIOrder
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortGammaPolynomial

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BesselIShortStrip
open Complex BesselI

/-- Uniform positive-order I-Bessel control with the sharp inverse-Gamma factor. -/
theorem exists_bound : ∃ C : ℝ, 0<C ∧ ∀ c t : ℝ, 0≤c → c≤5/4 →
    ∀ x : ℝ, 0<x → ‖besseli ((c:ℂ)+I*(t:ℂ)) x‖ ≤
      C*Real.exp x*(x/2)^c*Real.sqrt (Real.cosh (Real.pi*t)) := by
  obtain ⟨C,hC,hb⟩ := ShortGammaPolynomial.exists_inverse_bound
  refine ⟨C*Real.sqrt Real.pi,by positivity,?_⟩
  intro c t hc hc' x hx
  have hν : 0≤((c:ℂ)+I*(t:ℂ)).re := by simpa using hc
  have hG := hb (c+1/2) t (by constructor <;> linarith)
  have hi := BesselIOrder.norm_angularIntegral_le hν x
  rw [abs_of_pos hx] at hi
  have he : (c:ℂ)+I*(t:ℂ)+1/2=((c+1/2:ℝ):ℂ)+I*(t:ℂ) := by push_cast; ring
  rw [besseli,BesselJ.normalization,norm_mul,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),he]
  simp only [add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  calc
    _ = ((x/2)^c/Real.sqrt Real.pi)*‖Gamma (((c+1/2:ℝ):ℂ)+I*(t:ℂ))‖⁻¹ *
        ‖angularIntegral 0 ((c:ℂ)+I*(t:ℂ)) x‖ := by ring
    _ ≤ ((x/2)^c/Real.sqrt Real.pi)*(C*Real.sqrt (Real.cosh (Real.pi*t)))*
        (Real.exp x*Real.pi) := by gcongr
    _ = _ := by
      have hpi : Real.sqrt Real.pi≠0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsq := Real.sq_sqrt Real.pi_pos.le
      field_simp
      nlinarith [hsq]

end DirichletWeylBound.BesselIShortStrip
