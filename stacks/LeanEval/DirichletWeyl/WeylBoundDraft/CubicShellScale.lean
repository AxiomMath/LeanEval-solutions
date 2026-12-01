module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CubicShellScale

lemma cube {x T : ℝ}(hx : 0≤x)(hT : 0≤T) :
    (x^(1/3:ℝ)*T^(2/3:ℝ))^3=x*T^2 := by
  rw [mul_pow,←Real.rpow_mul_natCast hx (1/3) 3,←Real.rpow_mul_natCast hT (2/3) 3]
  norm_num

/-- The actual arithmetic cubic-root scale is comparable to Tr whenever the phase scale x/r²
is comparable to Tr. The constants are retained and the two scales are never identified. -/
theorem compare {x T r L : ℝ}(hx : 0<x)(hT : 0<T)(hr : 0<r)(hL : 1≤L)
    (hlo : T*r/L≤x/r^2)(hhi : x/r^2≤L*(T*r)) :
    T*r/L≤x^(1/3:ℝ)*T^(2/3:ℝ) ∧ x^(1/3:ℝ)*T^(2/3:ℝ)≤L*(T*r) := by
  let W := x^(1/3:ℝ)*T^(2/3:ℝ)
  have hW : 0<W := by dsimp [W];positivity
  have hL0 : 0<L := lt_of_lt_of_le zero_lt_one hL
  have hL3 : L≤L^3 := by simpa only [pow_one] using pow_le_pow_right₀ hL (by norm_num : 1≤3)
  have hcube : W^3=x*T^2 := cube hx.le hT.le
  have hl : (T*r)^3≤L*W^3 := by
    have h := (le_div_iff₀ (sq_pos_of_pos hr)).mp hlo
    have h' := mul_le_mul_of_nonneg_right h (sq_nonneg T)
    have he : (T*r/L)*r^2*T^2=(T*r)^3/L := by ring
    rw [he] at h'
    have hh := (div_le_iff₀ hL0).mp h'
    rw [hcube]
    nlinarith only [hh]
  have hu : W^3≤L*(T*r)^3 := by
    have h := (div_le_iff₀ (sq_pos_of_pos hr)).mp hhi
    have h' := mul_le_mul_of_nonneg_right h (sq_nonneg T)
    rw [hcube]
    have he : L*(T*r)^3 = L*(T*r)*r^2*T^2 := by ring
    rw [he]
    exact h'
  constructor
  · apply (div_le_iff₀ hL0).mpr
    apply (pow_le_pow_iff_left₀ (by positivity : 0≤T*r) (by positivity : 0≤W*L) (by norm_num : (3:ℕ)≠0)).mp
    calc
      _ ≤ L*W^3 := hl
      _ ≤ L^3*W^3 := mul_le_mul_of_nonneg_right hL3 (by positivity)
      _ = _ := by ring
  · apply (pow_le_pow_iff_left₀ hW.le (by positivity : 0≤L*(T*r)) (by norm_num : (3:ℕ)≠0)).mp
    calc
      _ ≤ L*(T*r)^3 := hu
      _ ≤ L^3*(T*r)^3 := mul_le_mul_of_nonneg_right hL3 (by positivity)
      _ = _ := by ring

/-- A lower comparison of positive scales controls the exact square-root ratio. -/
lemma sqrt_ratio {H U L : ℝ}(hU : 0<U)(hL : 0<L)(h : H/L≤U) :
    Real.sqrt H/Real.sqrt U≤Real.sqrt L := by
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hU)).mpr
  rw [←Real.sqrt_mul hL.le]
  exact Real.sqrt_le_sqrt (by have hh := (div_le_iff₀ hL).mp h; nlinarith only [hh])

end DirichletWeylBound.CubicShellScale
