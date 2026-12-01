module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianMellinKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GaussianMellinInversion
open Complex MeasureTheory GaussianMellinKernel

lemma normal_sqrt {ε : ℝ} (hε : 0<ε) :
    normal ε*Real.sqrt (4*Real.pi*ε)=1 := by
  have hπ : 0<Real.pi := Real.pi_pos
  have he : (Real.pi/ε)*(4*Real.pi*ε)=(2*Real.pi)^2 := by field_simp;ring
  unfold normal
  rw [div_mul_eq_mul_div,←Real.sqrt_mul (div_nonneg hπ.le hε.le),he,
    Real.sqrt_sq_eq_abs,abs_of_pos (by positivity : 0<2*Real.pi)]
  exact div_self (by positivity)

/-- Exact unnormalized vertical Gaussian inversion, retaining the half-density and angular phase. -/
lemma integral_kernel {ε : ℝ} (hε : 0<ε) (v σ u : ℝ) :
    (∫t : ℝ,kernel ε v ((σ:ℂ)+(t:ℂ)*Complex.I)*
      Complex.exp (((σ:ℂ)+(t:ℂ)*Complex.I)*u))=
      (Real.sqrt (4*Real.pi*ε):ℂ)*Complex.exp ((u/2-ε*u^2:ℝ)+Complex.I*v*u) := by
  have heps : (ε:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hε.ne'
  let b : ℂ := -((1/(4*ε):ℝ):ℂ)
  let c : ℂ := Complex.I*((((σ-1/2)/(2*ε)+u:ℝ):ℂ))
  let d : ℂ := (((σ-1/2)^2/(4*ε)+σ*u:ℝ):ℂ)+Complex.I*v*u
  have hb : b.re<0 := by dsimp [b];simp;positivity
  have hex (t : ℝ) : kernel ε v ((σ:ℂ)+((t+v:ℝ):ℂ)*Complex.I)*
      Complex.exp (((σ:ℂ)+((t+v:ℝ):ℂ)*Complex.I)*u)=
      Complex.exp (b*(t:ℂ)^2+c*t+d) := by
    rw [kernel,←Complex.exp_add]
    congr 1
    dsimp [b,c,d]
    push_cast
    field_simp [heps]
    ring_nf
    simp [Complex.I_sq] <;> ring
  rw [←integral_add_right_eq_self (fun t : ℝ=>kernel ε v ((σ:ℂ)+(t:ℂ)*Complex.I)*
    Complex.exp (((σ:ℂ)+(t:ℂ)*Complex.I)*u)) v]
  simp_rw [hex]
  rw [integral_cexp_quadratic hb c d]
  have hsqrt : ((Real.pi:ℂ)/(-b))^(1/2:ℂ)=(Real.sqrt (4*Real.pi*ε):ℂ) := by
    have he : (Real.pi:ℂ)/(-b)=((4*Real.pi*ε:ℝ):ℂ) := by dsimp [b];push_cast;field_simp [heps] <;> ring
    rw [he,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity : 0≤4*Real.pi*ε)]
    norm_num
  rw [hsqrt]
  congr 1
  congr 1
  dsimp [b,c,d]
  push_cast
  field_simp [heps]
  ring_nf
  simp [Complex.I_sq] <;> ring

/-- The actual normalized kernel exactly recovers Gaussian multiplication of the physical plane wave. -/
lemma normalized_integral {ε : ℝ} (hε : 0<ε) (v σ u : ℝ) :
    (normal ε:ℂ)*(∫t : ℝ,kernel ε v ((σ:ℂ)+(t:ℂ)*Complex.I)*
      Complex.exp (((σ:ℂ)+(t:ℂ)*Complex.I)*u))=
      Complex.exp ((u/2-ε*u^2:ℝ)+Complex.I*v*u) := by
  rw [integral_kernel hε,←mul_assoc,←Complex.ofReal_mul,normal_sqrt hε,Complex.ofReal_one,one_mul]

end DirichletWeylBound.GaussianMellinInversion
