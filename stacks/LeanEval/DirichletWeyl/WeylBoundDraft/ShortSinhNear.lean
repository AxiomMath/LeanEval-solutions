module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSinhReciprocal
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallNear
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPartialIBP
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.ShortSinhNear
open ShortSinhReciprocal

lemma deriv_scaled_phase (r c R u : ℝ) :
    deriv (fun u => phase r c (R*u)) u=R*(r*Real.cosh (R*u)+c) := by
  have hp := ((smooth_phase r c).differentiable (by simp) (R*u)).hasDerivAt
  rw [deriv_phase] at hp
  have hd := hp.comp u ((hasDerivAt_id u).const_mul R)
  change HasDerivAt (fun u => phase r c (R*u)) ((r*Real.cosh (R*u)+c)*(R*1)) u at hd
  convert hd.deriv using 1
  ring

lemma rescale (a : ℝ → ℂ) (H r c : ℝ) {R : ℝ} (hR : 0<R) :
    (∫ v : ℝ, ShortSmallCutoff.cutoff (v/R)*a v*CompactPartialIBP.osc H (phase r c) v)=
      (R : ℂ)*CompactPartialIBP.J 0 H (fun u => phase r c (R*u))
        (fun u => coefficient r c (R*u)) (ShortSmallNear.amplitude a 0 R) := by
  let f : ℝ → ℂ := fun v => ShortSmallCutoff.cutoff (v/R)*a v*CompactPartialIBP.osc H (phase r c) v
  have he : (fun u => f (R*u))=fun u => CompactPartialIBP.osc H (fun u => phase r c (R*u)) u*
      ShortSmallNear.amplitude a 0 R u := by
    funext u
    dsimp [f,ShortSmallNear.amplitude,ShortSmallCoshPhase.phase,CompactPartialIBP.osc]
    rw [mul_div_cancel_left₀ _ hR.ne']
    simp only [mul_zero,zero_mul,Complex.exp_zero,mul_one]
    ring
  have hi := Measure.integral_comp_mul_left f R
  rw [he,abs_of_pos (inv_pos.mpr hR),Complex.real_smul] at hi
  change (∫ v : ℝ, f v)=(R : ℂ)*∫ u : ℝ,
    CompactPartialIBP.osc H (fun u => phase r c (R*u)) u*ShortSmallNear.amplitude a 0 R u
  rw [hi,←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ hR.ne',Complex.ofReal_one,one_mul]

/-- Genuine compact integration by parts using the true nonlinear sinh slope. -/
theorem exists_bound (n : ℕ) {R : ℝ} (hR : 0<R) (hR1 : R≤1) : ∃ C : ℝ, 0<C ∧
    ∀ (a : ℝ → ℂ), ContDiff ℝ ∞ a → ∀ H r c Δ M : ℝ,
      0<H → |r|≤1 → |c|≤2 → 1≤Δ → 0≤M →
      (∀ v : ℝ, |v|≤2*R → 1/2≤|r*Real.cosh v+c|) →
      (∀ j≤n, ∀ v : ℝ, ‖iteratedDeriv j a v‖≤M*Δ^j) →
      ‖∫ v : ℝ, ShortSmallCutoff.cutoff (v/R)*a v*CompactPartialIBP.osc H (phase r c) v‖≤
        C*M*(Δ/H)^n := by
  obtain ⟨D,hD,hd⟩ := exists_derivative_bound n
  obtain ⟨A,hA,ha⟩ := ShortSmallNear.exists_amplitude_jet_bound n
  have hJC := CompactPartialIBP.jetConstant_nonneg n 0 (le_trans zero_le_one hD)
  let K := 6*CompactPartialIBP.jetConstant n 0 D*A*2^n/R^n
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨K+1,by positivity,?_⟩
  intro a hs H r c Δ M hH hr hc hΔ hM hsep hjet
  have hΔ0 : 0<Δ := by linarith
  have hw : ContDiff ℝ ∞ (fun u => coefficient r c (R*u)) := (smooth_coefficient r c).comp (by fun_prop)
  have hφ : ContDiff ℝ ∞ (fun u => phase r c (R*u)) := (smooth_phase r c).comp (by fun_prop)
  have hwb (j : ℕ) (hj : j≤n) (u : ℝ) (hu : u∈Icc (-2 : ℝ) 2) :
      ‖iteratedDeriv j (fun u => coefficient r c (R*u)) u‖≤D := by
    rw [iteratedDeriv_comp_const_smul ((smooth_coefficient r c).of_le (by simp)) R,
      norm_smul,Real.norm_eq_abs,abs_pow,abs_of_pos hR]
    have hv : |R*u|≤2 := by rw [abs_mul,abs_of_pos hR]; nlinarith [abs_le.mpr hu]
    exact (mul_le_mul_of_nonneg_left (hd r c hr hc j hj (R*u) hv) (by positivity)).trans
      (mul_le_of_le_one_left (by linarith) (pow_le_one₀ hR.le hR1))
  have hab (j : ℕ) (hj : j≤n) (u : ℝ) (hu : u∈Icc (-2 : ℝ) 2) :
      ‖iteratedDeriv j (ShortSmallNear.amplitude a 0 R) u‖≤A*M*(2*Δ)^n := by
    have h := ha a hs 0 R Δ M hR hR1 hΔ0.le hM hjet j hj u (abs_le.mpr hu)
    simp only [abs_zero,zero_mul,add_zero] at h
    apply h.trans
    have hbase : 1+Δ*R≤2*Δ := by nlinarith
    have hone : 1≤2*Δ := by linarith
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hbase j).trans
      (pow_le_pow_right₀ hone hj)) (by positivity)
  have hid (u : ℝ) (hu : u∈Icc (-2 : ℝ) 2) :
      coefficient r c (R*u)*(deriv (fun u => phase r c (R*u)) u : ℝ)=(R : ℂ) := by
    have hv : |R*u|≤2*R := by rw [abs_mul,abs_of_pos hR]; nlinarith [abs_le.mpr hu]
    have hh := coefficient_identity (hsep (R*u) hv)
    rw [deriv_phase] at hh
    rw [deriv_scaled_phase,Complex.ofReal_mul]
    calc
      _ = (R : ℂ)*(coefficient r c (R*u)*(r*Real.cosh (R*u)+c : ℝ)) := by ring
      _ = _ := by rw [hh,mul_one]
  have hb := CompactPartialIBP.norm_integral_le n H R D (A*M*(2*Δ)^n)
    (by norm_num : (-2:ℝ)≤2) hφ hw (ShortSmallNear.smooth_amplitude hs 0 R)
    (ShortSmallNear.support_amplitude a 0 R) (by linarith) (by positivity) hwb hab hid (mul_pos hH hR).ne'
  rw [rescale a H r c hR,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  calc
    _ ≤ R*((2-(-2)+2)*CompactPartialIBP.jetConstant n 0 D*(A*M*(2*Δ)^n)/|H*R|^n) :=
      mul_le_mul_of_nonneg_left hb hR.le
    _ ≤ 1*((2-(-2)+2)*CompactPartialIBP.jetConstant n 0 D*(A*M*(2*Δ)^n)/|H*R|^n) := by
      exact mul_le_mul_of_nonneg_right hR1 (by positivity)
    _ = K*M*(Δ/H)^n := by
      rw [abs_of_pos (mul_pos hH hR),mul_pow,div_pow,mul_pow]
      dsimp [K]
      ring
    _ ≤ (K+1)*M*(Δ/H)^n := by gcongr; linarith

end DirichletWeylBound.ShortSinhNear
