module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.NaturalModulusPowers

lemma natural_power_eq {q d a b c : ℝ} (hq : 0<q) (hd : 0<d)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a/q)^(-2:ℝ)*(d^2*b*c/q^2)^(-2:ℝ)*(a*b*c)^(1/4:ℝ)=
      q^6/d^4*(a^(-7/4:ℝ)*b^(-7/4:ℝ)*c^(-7/4:ℝ)) := by
  have h (x : ℝ) (hx : 0<x) : x^(-7/4:ℝ)*x^2=x^(1/4:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hx]
    norm_num
  have hprod : (a*b*c)^(1/4:ℝ)=a^(1/4:ℝ)*b^(1/4:ℝ)*c^(1/4:ℝ) := by
    rw [Real.mul_rpow (mul_pos ha hb).le hc.le,Real.mul_rpow ha.le hb.le]
  rw [Real.rpow_neg (div_pos ha hq).le,Real.rpow_neg (by positivity : 0≤d^2*b*c/q^2),
    Real.rpow_two,Real.rpow_two,hprod,← h a ha,← h b hb,← h c hc]
  field_simp

lemma product_three {a b c s : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a*b*c)^s=a^s*b^s*c^s := by
  rw [Real.mul_rpow (mul_pos ha hb).le hc.le,Real.mul_rpow ha.le hb.le]

lemma majorant {q d r p : ℝ} (hq : 1≤q) (hd : 1≤d) (hr : 0<r) (hp : 0≤p) :
    q^6/d^4*p/(q*r)^(3/2:ℝ)≤q^6*(r^(-3/2:ℝ)*(d^(-7/4:ℝ)*p)) := by
  have hq0 : 0<q := zero_lt_one.trans_le hq
  have hd0 : 0<d := zero_lt_one.trans_le hd
  have hd' : (1:ℝ)/d^4≤d^(-7/4:ℝ) := by
    rw [one_div,← Real.rpow_natCast,← Real.rpow_neg hd0.le]
    exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  have hr' : (1:ℝ)/(q*r)^(3/2:ℝ)≤r^(-3/2:ℝ) := by
    rw [one_div,← Real.rpow_neg (mul_pos hq0 hr).le]
    simpa only [neg_div] using Real.rpow_le_rpow_of_nonpos hr
      (le_mul_of_one_le_left hr.le hq) (by norm_num : (-3/2:ℝ)≤0)
  calc
    _ = q^6*((1/d^4)*p)*(1/(q*r)^(3/2:ℝ)) := by ring
    _ ≤ q^6*(d^(-7/4:ℝ)*p)*r^(-3/2:ℝ) := by gcongr
    _ = _ := by ring

lemma dyadic_cutoff {q : ℕ} (hq : 2≤q) (M : ℕ) :
    ∃N : ℕ,2*(q:ℝ)^(M:ℝ)≤(2:ℝ)^N ∧ (2:ℝ)^N≤(q:ℝ)^((M+2:ℕ):ℝ) := by
  have hq2 : (2:ℝ)≤q := by exact_mod_cast hq
  have hq1 : (1:ℝ)≤q := by linarith
  have hp : 1≤(q:ℝ)^M := one_le_pow₀ hq1
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (show (1:ℝ)≤2*(q:ℝ)^M by linarith) (by norm_num : (1:ℝ)<2)
  refine ⟨n+1,?_,?_⟩
  · simpa only [Real.rpow_natCast] using hn'.le
  · rw [Real.rpow_natCast]
    have hq4 : (4:ℝ)≤(q:ℝ)^2 := by nlinarith
    calc
      (2:ℝ)^(n+1) = 2^n*2 := pow_succ _ _
      _ ≤ (2*(q:ℝ)^M)*2 := mul_le_mul_of_nonneg_right hn (by norm_num)
      _ ≤ (q:ℝ)^M*(q:ℝ)^2 := by nlinarith [pow_nonneg (by positivity : (0:ℝ)≤q) M]
      _ = _ := (pow_add _ _ _).symm

end DirichletWeylBound.NaturalModulusPowers
