module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTest

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory
namespace DirichletWeylBound.AdmissibleShortPacketDensity

/-- The actual admissibility polynomial, in a form compatible with centered packet jets. -/
def polynomial (T t : ℝ) : ℝ := (4*t^2+1)/(4*T^2+1)

def density (T Δ b t : ℝ) : ℝ := polynomial T t * ShortPacketDensity.density T Δ b t

def scalar (j : ℕ) (s T Δ b t : ℝ) : ℂ :=
  (polynomial T t : ℂ) * ShortPacketDensity.scalar j s T Δ b t

lemma denominator_pos (T : ℝ) : 0 < 4*T^2+1 := by positivity

lemma polynomial_eq (T t : ℝ) :
    (polynomial T t : ℂ) = ((t:ℂ)^2+1/4)/((T:ℂ)^2+1/4) := by
  unfold polynomial
  push_cast
  have h : (4:ℂ)*(T:ℂ)^2+1 ≠ 0 := by
    exact_mod_cast (denominator_pos T).ne'
  have h' : (T:ℂ)^2+1/4 ≠ 0 := by
    intro h'
    apply h
    linear_combination 4*h'
  field_simp

lemma continuous_scalar (j : ℕ) (s T Δ b : ℝ) : Continuous (scalar j s T Δ b) := by
  have hp : Continuous (fun t : ℝ => (polynomial T t : ℂ)) := by unfold polynomial;fun_prop
  exact hp.mul (ShortPacketDensity.continuous_scalar j s T Δ b)

/-- The exact original corrected test is the sum of its two full-sech centered densities. -/
lemma density_add (T Δ t : ℝ) :
    ((density T Δ T t+density T Δ (-T) t : ℝ) : ℂ) =
      ((Δ:ℂ)*(T:ℂ))⁻¹*(t:ℂ)*(Real.tanh (Real.pi*t):ℂ)*AdmissibleShortTest.test T Δ (t:ℂ) := by
  rw [density,density,← mul_add,Complex.ofReal_mul,ShortPacketDensity.density_add,polynomial_eq]
  unfold AdmissibleShortTest.test
  ring

/-- No polynomial test factor is discarded: it mixes exactly three neighboring demodulated jets. -/
lemma scalar_decomposition (j : ℕ) {s : ℝ} (hs : s^2=1) (T Δ b t : ℝ) :
    scalar j s T Δ b t =
      (((4*b^2+1 : ℝ):ℂ)*ShortPacketDensity.scalar j s T Δ b t -
        4*(b:ℂ)*(s:ℂ)*I*ShortPacketDensity.scalar (j+1) s T Δ b t -
        ShortPacketDensity.scalar (j+2) s T Δ b t)/(4*(T:ℂ)^2+1) := by
  have hd : 4*(T:ℂ)^2+1 ≠ 0 := by exact_mod_cast (denominator_pos T).ne'
  have hs' : (s:ℂ)^2=1 := by exact_mod_cast hs
  unfold scalar polynomial ShortPacketDensity.scalar
  push_cast
  rw [pow_add,pow_add]
  field_simp
  ring_nf
  simp only [I_sq,hs']
  ring

/-- The exact three-jet correction preserves the centered Delta scale. -/
lemma norm_combination {s T Δ b A B C : ℝ} (j : ℕ)
    (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (z₀ z₁ z₂ : ℂ)
    (hz₀ : ‖z₀‖ ≤ A*Δ^j) (hz₁ : ‖z₁‖ ≤ B*Δ^(j+1)) (hz₂ : ‖z₂‖ ≤ C*Δ^(j+2)) :
    ‖(((4*b^2+1:ℝ):ℂ)*z₀-4*(b:ℂ)*(s:ℂ)*I*z₁-z₂)/(4*(T:ℂ)^2+1)‖ ≤
      (A+B+C)*Δ^j := by
  have hT : 0 ≤ T := by linarith
  have hD := denominator_pos T
  have hsabs : |s|=1 := by nlinarith [sq_abs s,abs_nonneg s]
  have hd : ‖4*(T:ℂ)^2+1‖=4*T^2+1 := by
    have he : 4*(T:ℂ)^2+1=((4*T^2+1:ℝ):ℂ) := by push_cast;rfl
    rw [he,Complex.norm_of_nonneg hD.le]
  have hcoef₀ : 4*b^2+1 ≤ 4*T^2+1 := by nlinarith [sq_abs b,mul_self_le_mul_self (abs_nonneg b) hb]
  have hcoef₁ : 4*|b| *Δ ≤ 4*T^2+1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0 ≤ Δ),
      mul_nonneg hT (sub_nonneg.mpr hDT)]
  have hcoef₂ : Δ^2 ≤ 4*T^2+1 := by
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ Δ) hDT]
  rw [norm_div,hd]
  have hn : ‖((4*b^2+1:ℝ):ℂ)*z₀-4*(b:ℂ)*(s:ℂ)*I*z₁-z₂‖ ≤
      ‖((4*b^2+1:ℝ):ℂ)*z₀‖+‖4*(b:ℂ)*(s:ℂ)*I*z₁‖+‖z₂‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  apply (div_le_div_of_nonneg_right hn hD.le).trans
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 4*b^2+1),
    Complex.norm_ofNat,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,hsabs,mul_one]
  apply (div_le_div_of_nonneg_right (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hz₀ (by positivity))
    (mul_le_mul_of_nonneg_left hz₁ (by positivity))) hz₂) hD.le).trans
  apply (div_le_iff₀ hD).mpr
  calc
    _ = (4*b^2+1)*A*Δ^j+(4*|b| *Δ)*B*Δ^j+Δ^2*C*Δ^j := by
      rw [pow_succ,show j+2=j+1+1 by omega,pow_succ,pow_succ]
      ring
    _ ≤ (4*T^2+1)*A*Δ^j+(4*T^2+1)*B*Δ^j+(4*T^2+1)*C*Δ^j := by
      gcongr
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortPacketDensity
