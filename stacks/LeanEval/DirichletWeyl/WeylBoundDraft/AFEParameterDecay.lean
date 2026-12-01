module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.AFEParameterDecay

def factor (A : ℝ) (j : ℕ) (H Y : ℝ) : ℝ := (1+Y/H^j)^(-A)
def pair (A H Y₁ Y₂ : ℝ) : ℝ := factor A 1 H Y₁*factor A 2 H Y₂

lemma factor_pos (A : ℝ) (j : ℕ) {H Y : ℝ} (hH : 0<H) (hY : 0≤Y) :
    0<factor A j H Y := by unfold factor;positivity
lemma pair_pos (A : ℝ) {H Y₁ Y₂ : ℝ} (hH : 0<H) (hY₁ : 0≤Y₁) (hY₂ : 0≤Y₂) :
    0<pair A H Y₁ Y₂ := mul_pos (factor_pos A 1 hH hY₁) (factor_pos A 2 hH hY₂)

lemma small_scale_bound {A x a z : ℝ} (hA : 0≤A) (hx : 0≤x) (ha : 0<a) (ha1 : a≤1) (hz : a≤z) :
    (1+z*x)^(-A)≤a^(-A)*(1+x)^(-A) := by
  rw [←Real.mul_rpow ha.le (by positivity)]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  nlinarith

lemma factor_mono {A H T Y : ℝ} (hA : 0≤A) (hH : 0<H) (hHT : H≤T) (hY : 0≤Y) (j : ℕ) :
    factor A j H Y≤factor A j T Y := by
  have hT : 0<T := hH.trans_le hHT
  unfold factor
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  gcongr

lemma factor_transport {A H T Y : ℝ} (hA : 0≤A) (hT : 0<T) (hTH : T≤H) (hY : 0≤Y) (j : ℕ) :
    factor A j H Y≤(H/T)^((j:ℝ)*A)*factor A j T Y := by
  have hH : 0<H := hT.trans_le hTH
  have hTH0 : 0<T/H := div_pos hT hH
  have hTH1 : T/H≤1 := (div_le_one hH).mpr hTH
  have h := small_scale_bound hA (show 0≤Y/T^j by positivity)
    (pow_pos hTH0 j) (pow_le_one₀ hTH0.le hTH1) (le_rfl : (T/H)^j≤(T/H)^j)
  have he : 1+(T/H)^j*(Y/T^j)=1+Y/H^j := by rw [div_pow];field_simp
  rw [he] at h
  apply h.trans_eq
  unfold factor
  congr 1
  rw [←Real.rpow_natCast,←Real.rpow_mul hTH0.le]
  rw [show (j:ℝ)*(-A)=-((j:ℝ)*A) by ring,Real.rpow_neg hTH0.le,Real.div_rpow hT.le hH.le,
    inv_div,Real.div_rpow hH.le hT.le]

/-- Transport arbitrary AFE decay to the fixed height, paying a normalized polynomial moment. -/
lemma pair_transport {A H T Y₁ Y₂ : ℝ} (hA : 0≤A) (hH : 0<H) (hT : 0<T)
    (hY₁ : 0≤Y₁) (hY₂ : 0≤Y₂) (N : ℕ) (hN : 3*A≤N) :
    pair A H Y₁ Y₂≤pair A T Y₁ Y₂*(1+(H/T)^N) := by
  by_cases hHT : H≤T
  · have hp : pair A H Y₁ Y₂≤pair A T Y₁ Y₂ := mul_le_mul
      (factor_mono hA hH hHT hY₁ 1) (factor_mono hA hH hHT hY₂ 2)
      (factor_pos A 2 hH hY₂).le (factor_pos A 1 hT hY₁).le
    exact hp.trans (le_mul_of_one_le_right (pair_pos A hT hY₁ hY₂).le (le_add_of_nonneg_right (by positivity)))
  · have hTH := le_of_lt (lt_of_not_ge hHT)
    have hratio : 0<H/T := div_pos hH hT
    have hratio1 : 1≤H/T := (le_div_iff₀ hT).mpr (by simpa using hTH)
    calc
      _ ≤ ((H/T)^((1:ℝ)*A)*factor A 1 T Y₁)*((H/T)^((2:ℝ)*A)*factor A 2 T Y₂) :=
        mul_le_mul (by simpa using factor_transport hA hT hTH hY₁ 1)
          (by simpa using factor_transport hA hT hTH hY₂ 2)
          (factor_pos A 2 hH hY₂).le (by have h:=factor_pos A 1 hT hY₁;positivity)
      _ = pair A T Y₁ Y₂*(H/T)^(3*A) := by
        rw [show 3*A=(1:ℝ)*A+2*A by ring,Real.rpow_add hratio]
        unfold pair
        ring
      _ ≤ pair A T Y₁ Y₂*(H/T)^N := by
        apply mul_le_mul_of_nonneg_left _ (pair_pos A hT hY₁ hY₂).le
        rw [←Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hratio1 hN
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (pair_pos A hT hY₁ hY₂).le

end DirichletWeylBound.AFEParameterDecay
