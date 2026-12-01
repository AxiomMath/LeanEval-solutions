module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaNegativeDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSummandDifferential

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaOddSummandDifferential
open Complex Filter TernaryTraceZero TernaryThetaMajorantDifferential TernaryThetaNegativeDifferential
open TernaryThetaSummandDifferential (weightLap)

/-- Second derivative product rule with actual local first-jet witnesses. -/
lemma second_mul {f g f₁ g₁ : ℝ → ℂ} {x : ℝ} {f₂ g₂ : ℂ}
    (hf : ∀ᶠ t in nhds x, HasDerivAt f (f₁ t) t)
    (hg : ∀ᶠ t in nhds x, HasDerivAt g (g₁ t) t)
    (hf₂ : HasDerivAt f₁ f₂ x) (hg₂ : HasDerivAt g₁ g₂ x) :
    deriv (deriv (fun t => f t * g t)) x = f₂*g x + 2*f₁ x*g₁ x + f x*g₂ := by
  have he : deriv (fun t => f t*g t) =ᶠ[nhds x] fun t => f₁ t*g t+f t*g₁ t := by
    filter_upwards [hf,hg] with t ht kt
    exact (ht.mul kt).deriv
  rw [he.deriv_eq,((hf₂.fun_mul hg.self_of_nhds).fun_add (hf.self_of_nhds.fun_mul hg₂)).deriv]
  ring

lemma second_const_mul (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    deriv (deriv (fun t => c*f t)) x = c*deriv (deriv f) x := by
  rw [deriv_const_mul_field',deriv_const_mul_field]

/-- The literal odd normalization, expressed as v times the even Gaussian and its negative coordinate. -/
def kernel (a x y u v : ℝ) (w : Fin 3 → ℝ) : ℂ :=
  (v:ℂ) * ((N x y w:ℂ) * TernaryThetaSummandDifferential.kernel a x y u v w)

lemma second_x (a x y u v : ℝ) (w : Fin 3 → ℝ) :
    deriv (deriv (fun t => kernel a t y u v w)) x = (v:ℂ) *
      (((Nxx x y w:ℂ) - 2*(a:ℂ)*(v:ℂ)*(Nx x y w:ℂ)*(Rx x y w:ℂ) +
        (N x y w:ℂ)*((a:ℂ)^2*(v:ℂ)^2*(Rx x y w:ℂ)^2-(a:ℂ)*(v:ℂ)*(Rxx x y w:ℂ))) *
          TernaryThetaSummandDifferential.kernel a x y u v w) := by
  simp only [kernel,second_const_mul]
  rw [second_mul (Eventually.of_forall (fun t => (TernaryThetaNegativeDifferential.derivative_x t y w).ofReal_comp))
    (Eventually.of_forall (fun t => TernaryThetaSummandDifferential.derivative_x a t y u v w))
    (TernaryThetaNegativeDifferential.derivative_xx x y w).ofReal_comp
    (TernaryThetaSummandDifferential.derivative_dx a x y u v w)]
  unfold TernaryThetaSummandDifferential.dx
  ring

lemma second_y (a x y u v : ℝ) (w : Fin 3 → ℝ) (hy : 0<y) :
    deriv (deriv (fun t => kernel a x t u v w)) y = (v:ℂ) *
      (((Nyy x y w:ℂ) - 2*(a:ℂ)*(v:ℂ)*(Ny x y w:ℂ)*(Ry x y w:ℂ) +
        (N x y w:ℂ)*((a:ℂ)^2*(v:ℂ)^2*(Ry x y w:ℂ)^2-(a:ℂ)*(v:ℂ)*(Ryy x y w:ℂ))) *
          TernaryThetaSummandDifferential.kernel a x y u v w) := by
  have hn : ∀ᶠ t in nhds y, HasDerivAt (fun t => (N x t w:ℂ)) (Ny x t w:ℂ) t := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact (TernaryThetaNegativeDifferential.derivative_y x t w ht.ne').ofReal_comp
  have hk : ∀ᶠ t in nhds y, HasDerivAt (fun t => TernaryThetaSummandDifferential.kernel a x t u v w)
      (TernaryThetaSummandDifferential.dy a x t u v w) t := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact TernaryThetaSummandDifferential.derivative_y a x t u v w ht.ne'
  simp only [kernel,second_const_mul]
  rw [second_mul hn hk (TernaryThetaNegativeDifferential.derivative_yy x y w hy.ne').ofReal_comp
    (TernaryThetaSummandDifferential.derivative_dy a x y u v w hy.ne')]
  unfold TernaryThetaSummandDifferential.dy
  ring

lemma derivative_u (a x y u v : ℝ) (w : Fin 3 → ℝ) :
    deriv (fun t => kernel a x y t v w) u =
      (a:ℂ)*I*((quadratic w:ℝ):ℂ)*kernel a x y u v w := by
  simp only [kernel,deriv_const_mul_field,TernaryThetaSummandDifferential.derivative_u]
  ring

lemma second_u (a x y u v : ℝ) (w : Fin 3 → ℝ) :
    deriv (deriv (fun t => kernel a x y t v w)) u =
      -((a:ℂ)^2*((quadratic w:ℝ):ℂ)^2)*kernel a x y u v w := by
  simp only [kernel,second_const_mul,TernaryThetaSummandDifferential.second_u]
  ring

lemma kernel_normalized_exp (a x y u v : ℝ) (w : Fin 3 → ℝ) :
    kernel a x y u v w = (N x y w:ℂ)*((v:ℂ)*TernaryThetaNormalizedExponential.value
      (-(a:ℂ)*(R x y w:ℂ)) ((a:ℂ)*I*(u:ℂ)*((quadratic w:ℝ):ℂ)) v) := by
  rw [kernel,TernaryThetaSummandDifferential.kernel_normalized_exp]
  ring

lemma derivative_ofReal (t : ℝ) : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
  simpa only [id_eq,ofReal_one] using (hasDerivAt_id t).ofReal_comp

lemma derivative_v (a x y u v : ℝ) (w : Fin 3 → ℝ) (hv : 0<v) :
    deriv (fun t => kernel a x y u t w) v =
      (-(a:ℂ)*(R x y w:ℂ)+3/(2*(v:ℂ)))*kernel a x y u v w := by
  have hv0 : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  simp_rw [kernel_normalized_exp]
  rw [deriv_const_mul_field,((derivative_ofReal v).fun_mul
    (TernaryThetaNormalizedExponential.derivative hv _ _)).deriv]
  unfold TernaryThetaNormalizedExponential.first
  field_simp
  ring

lemma second_v (a x y u v : ℝ) (w : Fin 3 → ℝ) (hv : 0<v) :
    deriv (deriv (fun t => kernel a x y u t w)) v =
      ((a:ℂ)^2*(R x y w:ℂ)^2-3*(a:ℂ)*(R x y w:ℂ)/(v:ℂ)+3/(4*(v:ℂ)^2))*
        kernel a x y u v w := by
  have hv0 : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hg : ∀ᶠ t in nhds v, HasDerivAt
      (TernaryThetaNormalizedExponential.value (-(a:ℂ)*(R x y w:ℂ)) ((a:ℂ)*I*(u:ℂ)*((quadratic w:ℝ):ℂ)))
      (TernaryThetaNormalizedExponential.first (-(a:ℂ)*(R x y w:ℂ)) ((a:ℂ)*I*(u:ℂ)*((quadratic w:ℝ):ℂ)) t) t := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with t ht
    exact TernaryThetaNormalizedExponential.derivative ht _ _
  simp_rw [kernel_normalized_exp]
  rw [second_const_mul]
  rw [second_mul (Eventually.of_forall derivative_ofReal) hg
    (hasDerivAt_const v (1:ℂ)) (TernaryThetaNormalizedExponential.derivative_first hv _ _)]
  unfold TernaryThetaNormalizedExponential.first TernaryThetaNormalizedExponential.second
  field_simp
  ring

/-- Source Laplacian of the actual odd Gaussian; all negative-coordinate derivatives are discharged. -/
lemma source_laplacian (a x y u v : ℝ) (w : Fin 3 → ℝ) (hy : 0<y) :
    weightLap 0 (fun s t => kernel a s t u v w) x y =
      (-2+10*(a:ℂ)*(v:ℂ)*(R x y w:ℂ)+2*(a:ℂ)*(v:ℂ)*((quadratic w:ℝ):ℂ)-
        4*(a:ℂ)^2*(v:ℂ)^2*((R x y w:ℂ)^2-((quadratic w:ℝ):ℂ)^2))*kernel a x y u v w := by
  have hN : (y:ℂ)^2*((Nxx x y w:ℂ)+(Nyy x y w:ℂ))=2*(N x y w:ℂ) := by
    exact_mod_cast laplacian_N x y w hy.ne'
  have hNR : (y:ℂ)^2*((Nx x y w:ℂ)*(Rx x y w:ℂ)+(Ny x y w:ℂ)*(Ry x y w:ℂ))=
      2*(N x y w:ℂ)*((R x y w:ℂ)+((quadratic w:ℝ):ℂ)) := by
    exact_mod_cast gradient_NR x y w hy.ne'
  have hL : (y:ℂ)^2*((Rxx x y w:ℂ)+(Ryy x y w:ℂ))=6*(R x y w:ℂ)-2*((quadratic w:ℝ):ℂ) := by
    exact_mod_cast laplacian_R x y w hy.ne'
  have hG : (y:ℂ)^2*((Rx x y w:ℂ)^2+(Ry x y w:ℂ)^2)=4*((R x y w:ℂ)^2-((quadratic w:ℝ):ℂ)^2) := by
    exact_mod_cast gradient_R x y w hy.ne'
  simp only [weightLap,ofReal_zero,mul_zero,zero_mul,add_zero,sub_zero,
    second_x,second_y a x y u v w hy]
  unfold kernel
  linear_combination -(v:ℂ)*TernaryThetaSummandDifferential.kernel a x y u v w*hN +
    2*(a:ℂ)*(v:ℂ)^2*TernaryThetaSummandDifferential.kernel a x y u v w*hNR +
    (a:ℂ)*(v:ℂ)^2*(N x y w:ℂ)*TernaryThetaSummandDifferential.kernel a x y u v w*hL -
    (a:ℂ)^2*(v:ℂ)^3*(N x y w:ℂ)*TernaryThetaSummandDifferential.kernel a x y u v w*hG

lemma target_laplacian (a x y u v : ℝ) (w : Fin 3 → ℝ) (hv : 0<v) :
    weightLap (-1/2) (fun s t => kernel a x y s t w) u v =
      (5/2*(a:ℂ)*(v:ℂ)*(R x y w:ℂ)+1/2*(a:ℂ)*(v:ℂ)*((quadratic w:ℝ):ℂ)-
        (a:ℂ)^2*(v:ℂ)^2*((R x y w:ℂ)^2-((quadratic w:ℝ):ℂ)^2))*kernel a x y u v w := by
  have hv0 : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  simp only [weightLap,second_u,second_v a x y u v w hv,derivative_u,
    derivative_v a x y u v w hv,ofReal_div,ofReal_neg,ofReal_one,ofReal_ofNat]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- Genuine odd scalar intertwining, with the essential additive shift two. -/
lemma intertwining (a x y u v : ℝ) (w : Fin 3 → ℝ) (hy : 0<y) (hv : 0<v) :
    weightLap 0 (fun s t => kernel a s t u v w) x y =
      4*weightLap (-1/2) (fun s t => kernel a x y s t w) u v-2*kernel a x y u v w := by
  rw [source_laplacian a x y u v w hy,target_laplacian a x y u v w hv]
  ring

lemma height_three_half (v : ℝ) (hv : 0<v) : v^(3/2:ℝ)=v*Real.sqrt v := by
  rw [show (3/2:ℝ)=1+1/2 by ring,Real.rpow_add hv,Real.rpow_one,Real.sqrt_eq_rpow]

/-- Exact identification with the original Schwartz-map odd summand and its v^(3/2) normalization. -/
lemma kernel_eq_test (z τ : UpperHalfPlane) (w : Fin 3 → ℝ) :
    kernel (2*Real.pi) z.re z.im τ.re τ.im w =
      ((τ.im^(3/2:ℝ):ℝ):ℂ)*TernaryThetaOddSchwartz.test z τ w := by
  rw [kernel,TernaryThetaSummandDifferential.kernel_eq_scalarTerm,N_eq_negative,
    TernaryThetaOddSchwartz.test_apply,height_three_half τ.im τ.im_pos]
  push_cast
  ring

end DirichletWeylBound.TernaryThetaOddSummandDifferential
