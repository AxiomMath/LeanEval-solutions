module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareBessel
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PoincareKLSeed
open Complex MeasureTheory Set OriginalPoincareBessel
open scoped ComplexConjugate

/-- Exact spatial realization connecting the original Poincare and KL normalizations. -/
def seed (c : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ := (Real.sqrt y:ℂ)*f (c*y)

def forward (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x in Ioi (0:ℝ), f x/(x:ℂ)*BesselK.K (I*(t:ℂ)) x

lemma continuous (c : ℝ) {f : ℝ → ℂ} (hf : Continuous f) : Continuous (seed c f) := by
  unfold seed
  fun_prop

lemma support {c : ℝ} (hc : 0<c) (f : ℝ → ℂ) {a b : ℝ}
    (hs : Function.support f⊆Icc a b) :
    Function.support (seed c f)⊆Icc (a/c) (b/c) := by
  intro y hy
  have hz : f (c*y)≠0 := by
    intro hz
    exact hy (by simp [seed,hz])
  have h := hs hz
  exact ⟨(div_le_iff₀ hc).mpr (by simpa [mul_comm] using h.1),
    (le_div_iff₀ hc).mpr (by simpa [mul_comm] using h.2)⟩

lemma norm_density {c : ℝ} (hc : 0<c) (f : ℝ → ℂ) {y : ℝ} (hy : 0<y) :
    ‖seed c f y‖^2/y^2=c*(‖f (c*y)‖^2/(c*y)) := by
  rw [seed,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hy.le]
  field_simp

lemma integrable_energy {c : ℝ} (hc : 0<c) (f : ℝ → ℂ)
    (hf : IntegrableOn (fun x:ℝ => ‖f x‖^2/x) (Ioi 0)) :
    IntegrableOn (fun y:ℝ => ‖seed c f y‖^2/y^2) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun x:ℝ => ‖f x‖^2/x) 0 hc).mpr
    (by simpa only [mul_zero] using hf)
  apply (h.const_mul c).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (norm_density hc f hy).symm

/-- Exact preservation of the dx/x spatial norm by the original square-root seed. -/
theorem energy_eq {c : ℝ} (hc : 0<c) (f : ℝ → ℂ) :
    (∫ y in Ioi (0:ℝ),‖seed c f y‖^2/y^2)=∫ x in Ioi (0:ℝ),‖f x‖^2/x := by
  calc
    _ = ∫ y in Ioi (0:ℝ),c*(‖f (c*y)‖^2/(c*y)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => norm_density hc f hy)
    _ = _ := by
      rw [integral_const_mul,integral_comp_mul_left_Ioi (fun x:ℝ => ‖f x‖^2/x) 0 hc,
        mul_zero,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]

lemma transform_integrand (f : ℝ → ℂ) (t : ℝ) {y : ℝ} (hy : 0<y) :
    seed (2*Real.pi) f y/(y:ℂ)^2*conj (profile (I*(t:ℂ)) 1 y)=
      (2*Real.pi:ℝ)*(f ((2*Real.pi)*y)/(((2*Real.pi)*y:ℝ):ℂ)*
        BesselK.K (I*(t:ℂ)) ((2*Real.pi)*y)) := by
  have hs : (Real.sqrt y:ℂ)^2=(y:ℂ) := by exact_mod_cast Real.sq_sqrt hy.le
  have hy0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hp : (2*Real.pi:ℂ)≠0 := by exact_mod_cast (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos).ne'
  have hk := Complex.conj_eq_iff_im.mpr (BesselK.K_imaginary_order_im t ((2*Real.pi)*y))
  simp only [seed,profile,Int.cast_one,abs_one,mul_one,map_mul,conj_ofReal,hk,ofReal_mul,ofReal_ofNat]
  field_simp
  linear_combination f ((2*Real.pi)*y)*BesselK.K (I*(t:ℂ)) ((2*Real.pi)*y)*hs

/-- The literal original K transform of the square-root seed is the conventional forward KL integral. -/
theorem transform_eq (f : ℝ → ℂ) (t : ℝ) :
    transform (I*(t:ℂ)) 1 (seed (2*Real.pi) f)=forward f t := by
  have hp : (0:ℝ)<2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hpC : (2*Real.pi:ℂ)≠0 := by exact_mod_cast hp.ne'
  unfold transform forward
  calc
    _ = ∫ y in Ioi (0:ℝ),(2*Real.pi:ℝ)*(f ((2*Real.pi)*y)/(((2*Real.pi)*y:ℝ):ℂ)*
        BesselK.K (I*(t:ℂ)) ((2*Real.pi)*y)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => transform_integrand f t hy)
    _ = _ := by
      rw [integral_const_mul,integral_comp_mul_left_Ioi
        (fun x:ℝ => f x/(x:ℂ)*BesselK.K (I*(t:ℂ)) x) 0 hp,mul_zero,Complex.real_smul]
      push_cast
      rw [←mul_assoc,mul_inv_cancel₀ hpC,one_mul]

end DirichletWeylBound.PoincareKLSeed
