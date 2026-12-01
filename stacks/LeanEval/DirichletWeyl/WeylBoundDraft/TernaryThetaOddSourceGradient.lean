module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSummandDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetGradient
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddGaussianBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddPolynomialEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaOddSourceGradient
open Complex UpperHalfPlane TernaryThetaMajorantDifferential TernaryThetaNegativeDifferential
open TernaryThetaOddSchwartz

def dx (a x y u v : ℝ) (w : Fin 3→ℝ) : ℂ := (v:ℂ)*
  ((Nx x y w:ℂ)*TernaryThetaSummandDifferential.kernel a x y u v w+
    (N x y w:ℂ)*TernaryThetaSummandDifferential.dx a x y u v w)

def dy (a x y u v : ℝ) (w : Fin 3→ℝ) : ℂ := (v:ℂ)*
  ((Ny x y w:ℂ)*TernaryThetaSummandDifferential.kernel a x y u v w+
    (N x y w:ℂ)*TernaryThetaSummandDifferential.dy a x y u v w)

lemma derivative_x (a x y u v : ℝ) (w : Fin 3→ℝ) :
    HasDerivAt (fun t => TernaryThetaOddSummandDifferential.kernel a t y u v w) (dx a x y u v w) x :=
  (((TernaryThetaNegativeDifferential.derivative_x x y w).ofReal_comp).fun_mul
    (TernaryThetaSummandDifferential.derivative_x a x y u v w)).const_mul (v:ℂ)

lemma derivative_y (a x y u v : ℝ) (w : Fin 3→ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun t => TernaryThetaOddSummandDifferential.kernel a x t u v w) (dy a x y u v w) y :=
  (((TernaryThetaNegativeDifferential.derivative_y x y w hy).ofReal_comp).fun_mul
    (TernaryThetaSummandDifferential.derivative_y a x y u v w hy)).const_mul (v:ℂ)

lemma negative_first_bound (z : ℍ) (w : Fin 3→ℝ) :
    z.im*|Nx z.re z.im w|≤4*(1+TernaryThetaMajorant.majorant z w) ∧
    z.im*|Ny z.re z.im w|≤4*(1+TernaryThetaMajorant.majorant z w) := by
  have h := gradient_N z.re z.im w z.im_pos.ne'
  rw [N_eq_negative] at h
  have hN := TernaryThetaOddVectorBounds.negative_sq_le z w
  have hQ := (le_abs_self (TernaryTraceZero.quadratic w)).trans (TernaryThetaMajorant.controls_quadratic z w)
  have hR := TernaryThetaMajorant.nonneg z w
  have hx : 0≤z.im^2*(Nx z.re z.im w)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hy : 0≤z.im^2*(Ny z.re z.im w)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity : 0≤4*(1+TernaryThetaMajorant.majorant z w))).mp
    rw [mul_pow,sq_abs]
    nlinarith [sq_nonneg (TernaryThetaMajorant.majorant z w)]
  · apply (sq_le_sq₀ (by positivity) (by positivity : 0≤4*(1+TernaryThetaMajorant.majorant z w))).mp
    rw [mul_pow,sq_abs]
    nlinarith [sq_nonneg (TernaryThetaMajorant.majorant z w)]

lemma even_first_bound (z τ : ℍ) (w : Fin 3→ℝ) :
    z.im*‖TernaryThetaSummandDifferential.dx (2*Real.pi) z.re z.im τ.re τ.im w‖≤
      (2*(2*Real.pi)*τ.im*TernaryThetaMajorant.majorant z w)*
        ‖TernaryThetaSummandDifferential.kernel (2*Real.pi) z.re z.im τ.re τ.im w‖ ∧
    z.im*‖TernaryThetaSummandDifferential.dy (2*Real.pi) z.re z.im τ.re τ.im w‖≤
      (2*(2*Real.pi)*τ.im*TernaryThetaMajorant.majorant z w)*
        ‖TernaryThetaSummandDifferential.kernel (2*Real.pi) z.re z.im τ.re τ.im w‖ := by
  have h := TernaryThetaCosetGradient.majorant_first_bound z w
  simp only [TernaryThetaSummandDifferential.dx,TernaryThetaSummandDifferential.dy,norm_mul,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos τ.im_pos,abs_of_pos Real.pi_pos,show |(2:ℝ)|=2 from by norm_num]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h.1
      (by positivity : 0≤2*Real.pi*τ.im*‖TernaryThetaSummandDifferential.kernel (2*Real.pi) z.re z.im τ.re τ.im w‖)]
  · nlinarith only [mul_le_mul_of_nonneg_left h.2
      (by positivity : 0≤2*Real.pi*τ.im*‖TernaryThetaSummandDifferential.kernel (2*Real.pi) z.re z.im τ.re τ.im w‖)]

lemma product_bound {y v A R : ℝ} (hy : 0≤y) (hv : 0≤v) (hA : 0≤A) (hR : 0≤R)
    (K N D E : ℂ) (hN : ‖N‖≤2*(1+R)) (hD : y*‖D‖≤4*(1+R))
    (hE : y*‖E‖≤2*A*R*‖K‖) :
    y*‖(v:ℂ)*(D*K+N*E)‖≤4*v*(1+A)*(1+R)^2*‖K‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv]
  calc
    _ ≤ y*(v*(‖D*K‖+‖N*E‖)) := by gcongr;exact norm_add_le _ _
    _ = v*((y*‖D‖)*‖K‖+‖N‖*(y*‖E‖)) := by simp only [norm_mul];ring
    _ ≤ v*(4*(1+R)*‖K‖+(2*(1+R))*(2*A*R*‖K‖)) := by gcongr
    _ = 4*v*(1+R)*(1+A*R)*‖K‖ := by ring
    _ ≤ 4*v*(1+R)*((1+A)*(1+R))*‖K‖ := by gcongr;nlinarith
    _ = _ := by ring

lemma scaled_bound (z τ : ℍ) (w : Fin 3→ℝ) :
    z.im*‖dx (2*Real.pi) z.re z.im τ.re τ.im w‖≤
      4*τ.im*(1+2*Real.pi*τ.im)*(1+TernaryThetaMajorant.majorant z w)^2*
        ‖TernaryThetaSummandDifferential.kernel (2*Real.pi) z.re z.im τ.re τ.im w‖ ∧
    z.im*‖dy (2*Real.pi) z.re z.im τ.re τ.im w‖≤
      4*τ.im*(1+2*Real.pi*τ.im)*(1+TernaryThetaMajorant.majorant z w)^2*
        ‖TernaryThetaSummandDifferential.kernel (2*Real.pi) z.re z.im τ.re τ.im w‖ := by
  have hn : ‖(N z.re z.im w:ℂ)‖≤2*(1+TernaryThetaMajorant.majorant z w) := by
    rw [N_eq_negative,Complex.norm_real,Real.norm_eq_abs]
    exact TernaryThetaOddGaussianBound.negative_le z w
  have h := negative_first_bound z w
  have he := even_first_bound z τ w
  constructor
  · apply product_bound z.im_pos.le τ.im_pos.le (by positivity) (TernaryThetaMajorant.nonneg z w) _ _ _ _ hn
    · simpa only [Complex.norm_real,Real.norm_eq_abs] using h.1
    · convert he.1 using 1; ring
  · apply product_bound z.im_pos.le τ.im_pos.le (by positivity) (TernaryThetaMajorant.nonneg z w) _ _ _ _ hn
    · simpa only [Complex.norm_real,Real.norm_eq_abs] using h.2
    · convert he.2 using 1; ring

lemma scaled_envelope (τ : ℍ) : ∃C : ℝ,0≤C ∧ ∀z : ℍ,∀w : Fin 3→ℝ,
    z.im*‖dx (2*Real.pi) z.re z.im τ.re τ.im w‖≤C*Real.exp (-(Real.pi*τ.im)*TernaryThetaMajorant.majorant z w) ∧
    z.im*‖dy (2*Real.pi) z.re z.im τ.re τ.im w‖≤C*Real.exp (-(Real.pi*τ.im)*TernaryThetaMajorant.majorant z w) := by
  let D := Real.exp (Real.pi*τ.im)*((2:ℕ).factorial:ℝ)/(Real.pi*τ.im)^2
  let A := 4*τ.im*(1+2*Real.pi*τ.im)*Real.sqrt τ.im
  have hA : 0≤A := by dsimp [A];positivity
  have hD : 0≤D := by dsimp [D];positivity
  refine ⟨A*D,mul_nonneg hA hD,?_⟩
  intro z w
  have h := scaled_bound z τ w
  have hpol := TernaryThetaOddPolynomialEnvelope.one_add_exp_bound
    (by positivity : 0<Real.pi*τ.im) (TernaryThetaMajorant.nonneg z w) 2
  have hb : 4*τ.im*(1+2*Real.pi*τ.im)*(1+TernaryThetaMajorant.majorant z w)^2*
      ‖TernaryThetaSummandDifferential.kernel (2*Real.pi) z.re z.im τ.re τ.im w‖≤
        A*D*Real.exp (-(Real.pi*τ.im)*TernaryThetaMajorant.majorant z w) := by
    rw [TernaryThetaSummandDifferential.kernel_eq_scalarTerm,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),TernaryThetaCosetTauRegularity.norm_scalarTerm]
    calc
      _ = A*((1+TernaryThetaMajorant.majorant z w)^2*
          Real.exp (-(Real.pi*τ.im)*TernaryThetaMajorant.majorant z w))*
            Real.exp (-(Real.pi*τ.im)*TernaryThetaMajorant.majorant z w) := by
        rw [mul_assoc A, mul_assoc ((1+TernaryThetaMajorant.majorant z w)^2),←Real.exp_add]
        have he : -(Real.pi*τ.im)*TernaryThetaMajorant.majorant z w +
            -(Real.pi*τ.im)*TernaryThetaMajorant.majorant z w =
              -(2*Real.pi*τ.im)*TernaryThetaMajorant.majorant z w := by ring
        rw [he]
        dsimp [A]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpol hA) (Real.exp_pos _).le
  exact ⟨h.1.trans hb,h.2.trans hb⟩

end DirichletWeylBound.TernaryThetaOddSourceGradient
