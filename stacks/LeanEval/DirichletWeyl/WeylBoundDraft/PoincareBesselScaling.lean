module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareBessel
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PoincareBesselScaling
open Complex MeasureTheory Set OriginalPoincareBessel
open scoped ComplexConjugate

/-- The unitary scaling of the actual vertical seed at a positive Fourier index. -/
def seed (n : ℕ) (φ : ℝ → ℂ) (y : ℝ) : ℂ := (Real.sqrt n:ℂ)⁻¹*φ ((n:ℝ)*y)

lemma continuous (n : ℕ) (φ : ℝ → ℂ) (hφ : Continuous φ) : Continuous (seed n φ) := by
  unfold seed
  fun_prop

lemma support (n : ℕ) (hn : 0<n) (φ : ℝ → ℂ) {a b : ℝ}
    (hs : Function.support φ ⊆ Icc a b) :
    Function.support (seed n φ) ⊆ Icc (a/(n:ℝ)) (b/(n:ℝ)) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  intro y hy
  have hφ : φ ((n:ℝ)*y)≠0 := by
    intro hz
    exact hy (by simp [seed,hz])
  have h := hs hφ
  exact ⟨(div_le_iff₀ hnR).mpr (by simpa [mul_comm] using h.1),
    (le_div_iff₀ hnR).mpr (by simpa [mul_comm] using h.2)⟩

/-- A bounded positive family has one common compact support interval. -/
lemma support_uniform (n N : ℕ) (hn : 0<n) (hN : n≤N) (φ : ℝ → ℂ) {a b : ℝ}
    (ha : 0<a) (hb : 0≤b) (hs : Function.support φ ⊆ Icc a b) :
    Function.support (seed n φ) ⊆ Icc (a/(N:ℝ)) b := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hNR : (n:ℝ)≤N := by exact_mod_cast hN
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  intro y hy
  have h := support n hn φ hs hy
  exact ⟨(div_le_div_of_nonneg_left ha.le hnR hNR).trans h.1,
    h.2.trans ((div_le_iff₀ hnR).mpr (le_mul_of_one_le_right hb hn1))⟩

lemma profile_scale (ν : ℂ) (n : ℕ) (hn : 0<n) {y : ℝ} (_hy : 0<y) :
    profile ν (n:ℤ) y=(Real.sqrt n:ℂ)⁻¹*profile ν 1 ((n:ℝ)*y) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn0 : (Real.sqrt n:ℂ)≠0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hnR).ne'
  unfold profile
  simp only [Int.cast_natCast,abs_of_nonneg hnR.le,Int.cast_one,abs_one,mul_one]
  rw [Real.sqrt_mul hnR.le]
  push_cast
  have he : 2*Real.pi*(n:ℝ)*y=2*Real.pi*((n:ℝ)*y) := by ring
  rw [he]
  field_simp

lemma integrand_scale (ν : ℂ) (n : ℕ) (hn : 0<n) (φ : ℝ → ℂ) {y : ℝ} (hy : 0<y) :
    seed n φ y/(y:ℂ)^2*conj (profile ν (n:ℤ) y)=
      (n:ℂ)*(φ ((n:ℝ)*y)/((n:ℝ)*y:ℂ)^2*conj (profile ν 1 ((n:ℝ)*y))) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn0 : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs0 : (Real.sqrt n:ℂ)≠0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hnR).ne'
  have hy0 : (y:ℂ)≠0 := ofReal_ne_zero.mpr hy.ne'
  have hs : (Real.sqrt n:ℂ)^2=(n:ℂ) := by exact_mod_cast Real.sq_sqrt hnR.le
  rw [seed,profile_scale ν n hn hy]
  simp only [map_mul,map_inv₀,conj_ofReal]
  push_cast
  field_simp
  linear_combination -φ ((n:ℝ)*y)*conj (profile ν 1 ((n:ℝ)*y))*hs

/-- Every positive index has exactly the same actual K transform after unitary seed scaling. -/
theorem transform_eq (ν : ℂ) (n : ℕ) (hn : 0<n) (φ : ℝ → ℂ) :
    transform ν (n:ℤ) (seed n φ)=transform ν 1 φ := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hn0 : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold transform
  calc
    _ = ∫ y in Ioi (0:ℝ), (n:ℂ)*(φ ((n:ℝ)*y)/((n:ℝ)*y:ℂ)^2*
        conj (profile ν 1 ((n:ℝ)*y))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact integrand_scale ν n hn φ hy
    _ = _ := by
      rw [integral_const_mul]
      have h := integral_comp_mul_left_Ioi (fun y : ℝ =>
        φ y/(y:ℂ)^2*conj (profile ν 1 y)) 0 hnR
      simp only [ofReal_mul,ofReal_natCast,mul_zero] at h
      simp only [ofReal_natCast]
      rw [h,Complex.real_smul]
      push_cast
      rw [←mul_assoc,mul_inv_cancel₀ hn0,one_mul]

end DirichletWeylBound.PoincareBesselScaling
