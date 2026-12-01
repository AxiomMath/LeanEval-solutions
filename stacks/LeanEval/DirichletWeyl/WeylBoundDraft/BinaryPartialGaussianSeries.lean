module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryThetaPartialPoisson

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryPartialGaussianSeries
open Classical Complex
variable (q : ℕ) [NeZero q]

/-- The literal double Gaussian Poisson term before selecting a horizontal Fourier mode. -/
def term (K : ZMod q→ZMod q→ℂ) (y t x : ℝ) (p : ℤ × ℤ) : ℂ :=
  BoundaryPartialFourier.value q K (p.1:ZMod q) (-(p.2:ZMod q))*
    (Real.exp (-(Real.pi*t*y)*(p.1:ℝ)^2):ℂ)*
      (Real.exp (-(Real.pi*y/((q:ℝ)^2*t))*(p.2:ℝ)^2):ℂ)*
        Complex.exp (2*Real.pi*Complex.I*p.2*((p.1:ℝ)*x/(q:ℝ)))

lemma norm_term (K : ZMod q→ZMod q→ℂ) (y t x : ℝ) (p : ℤ × ℤ) :
    ‖term q K y t x p‖=‖BoundaryPartialFourier.value q K (p.1:ZMod q) (-(p.2:ZMod q))‖*
      Real.exp (-(Real.pi*t*y)*(p.1:ℝ)^2)*Real.exp (-(Real.pi*y/((q:ℝ)^2*t))*(p.2:ℝ)^2) := by
  have hp := PeriodicPoisson.norm_phase p.2 ((p.1:ℝ)*x) (q:ℝ)
  simp only [Complex.ofReal_mul] at hp
  rw [term,norm_mul,norm_mul,norm_mul,hp,mul_one]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

lemma summable_gaussian {a : ℝ} (ha : 0<a) :
    Summable (fun n : ℤ=>Real.exp (-a*(n:ℝ)^2)) := by
  have h := (PeriodicPoisson.summable_int (SchwartzGaussianMultiplier.gaussian a ha)).norm
  simpa only [SchwartzGaussianMultiplier.gaussian_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] using h

lemma summable_norm (K : ZMod q→ZMod q→ℂ) {y t : ℝ} (hy : 0<y) (ht : 0<t) (x : ℝ) :
    Summable (fun p : ℤ × ℤ=>‖term q K y t x p‖) := by
  let C := ∑c : ZMod q,∑k : ZMod q,‖BoundaryPartialFourier.value q K c k‖
  have hb (c k : ZMod q) : ‖BoundaryPartialFourier.value q K c k‖≤C := by
    exact (Finset.single_le_sum (fun k _=>norm_nonneg (BoundaryPartialFourier.value q K c k))
      (Finset.mem_univ k)).trans (Finset.single_le_sum
        (fun c _=>Finset.sum_nonneg (fun k _=>norm_nonneg (BoundaryPartialFourier.value q K c k)))
        (Finset.mem_univ c))
  have ha := summable_gaussian (mul_pos (mul_pos Real.pi_pos ht) hy)
  have hb' := summable_gaussian (div_pos (mul_pos Real.pi_pos hy)
    (mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos q))) ht))
  have hs : Summable (fun p : ℤ × ℤ=>Real.exp (-(Real.pi*t*y)*(p.1:ℝ)^2)*
      Real.exp (-(Real.pi*y/((q:ℝ)^2*t))*(p.2:ℝ)^2)) :=
    summable_mul_of_summable_norm
      (f:=fun c : ℤ=>Real.exp (-(Real.pi*t*y)*(c:ℝ)^2))
      (g:=fun m : ℤ=>Real.exp (-(Real.pi*y/((q:ℝ)^2*t))*(m:ℝ)^2)) ha.norm hb'.norm
  apply (hs.mul_left C).of_nonneg_of_le (fun p=>norm_nonneg _) (fun p=>?_)
  rw [norm_term]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb _ _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq (by ring)

/-- The actual full theta function as an absolutely summable double Poisson series. -/
lemma theta_eq (A : (Fin 2→Fin q)→ℂ) (z : UpperHalfPlane) {t : ℝ} (ht : 0<t) :
    BinaryPeriodicTheta.theta q A z t=(t/z.im:ℂ)^(-(1/2:ℂ))*
      ∑'p : ℤ × ℤ,term q (BinaryThetaPartialPoisson.coefficient q A) z.im t z.re p := by
  have hs := (summable_norm q (BinaryThetaPartialPoisson.coefficient q A) z.im_pos ht z.re).of_norm
  rw [hs.tsum_prod,BinaryThetaPartialPoisson.theta_poisson q A z ht,←tsum_mul_left]
  apply tsum_congr
  intro c
  rw [←tsum_mul_left,←tsum_mul_left]
  apply tsum_congr
  intro m
  unfold term
  rw [Complex.ofReal_exp,Complex.ofReal_exp]
  have he : -(Real.pi:ℂ)/(t/z.im:ℂ)*((m:ℝ)/(q:ℝ):ℂ)^2=
      ((-(Real.pi*z.im/((q:ℝ)^2*t))*(m:ℝ)^2:ℝ):ℂ) := by
    push_cast
    field_simp
  rw [he]
  push_cast
  ring

end DirichletWeylBound.BinaryPartialGaussianSeries
