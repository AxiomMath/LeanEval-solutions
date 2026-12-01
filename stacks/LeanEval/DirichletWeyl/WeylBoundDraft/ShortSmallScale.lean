module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.ShortSmallScale

lemma scale_geometry {T Δ H x : ℝ} (hH : 1≤H) (hHD : H≤Δ) (hDT : Δ^2≤T)
    (hx : 0≤x) (hxH : x*H^2≤Δ*T) :
    0<H/Δ ∧ H/Δ≤1 ∧
      (1+Δ*(H/Δ)+x*(H/Δ)^2)/(T*(H/Δ))≤3/H := by
  have hH0 : 0<H := by linarith
  have hD : 1≤Δ := hH.trans hHD
  have hD0 : 0<Δ := by linarith
  have hDT' : Δ≤T := by nlinarith
  have hT0 : 0<T := by linarith
  have hDH : Δ*H≤T := (mul_le_mul_of_nonneg_left hHD hD0.le).trans (by nlinarith)
  refine ⟨div_pos hH0 hD0,(div_le_one hD0).mpr hHD,?_⟩
  have h₁ : 1/(T*(H/Δ))≤1/H := by
    apply one_div_le_one_div_of_le hH0
    calc
      H ≤ T*H/Δ := (le_div_iff₀ hD0).mpr (by nlinarith)
      _ = T*(H/Δ) := by ring
  have h₂ : Δ/T≤1/H := (div_le_div_iff₀ hT0 hH0).mpr (by simpa using hDH)
  have h₃ : x*(H/Δ)/T≤1/H := by
    apply (div_le_div_iff₀ hT0 hH0).mpr
    rw [show x*(H/Δ)*H=x*H^2/Δ by ring]
    exact (div_le_iff₀ hD0).mpr (by simpa [mul_comm] using hxH)
  calc
    _ = 1/(T*(H/Δ))+Δ/T+x*(H/Δ)/T := by field_simp
    _ ≤ 1/H+1/H+1/H := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

lemma scale_remainder (n : ℕ) {T Δ H x : ℝ} (hH : 1≤H) (hHD : H≤Δ) (hDT : Δ^2≤T)
    (hx : 0≤x) (hxH : x*H^2≤Δ*T) :
    (H/Δ)*((1+Δ*(H/Δ)+x*(H/Δ)^2)/(T*(H/Δ)))^n+
      1/Δ/(1+Δ*(H/Δ))^n ≤ (3^n+1)/H^n := by
  obtain ⟨hR,hR1,hratio⟩ := scale_geometry hH hHD hDT hx hxH
  have hD0 : 0<Δ := by linarith
  have hH0 : 0<H := by linarith
  have hT0 : 0<T := by nlinarith
  have hnear : (H/Δ)*((1+Δ*(H/Δ)+x*(H/Δ)^2)/(T*(H/Δ)))^n≤3^n/H^n := by
    calc
      _ ≤ 1*(3/H)^n := mul_le_mul hR1 (pow_le_pow_left₀ (by positivity) hratio n) (by positivity) (by positivity)
      _ = _ := by rw [one_mul,div_pow]
  have htail : 1/Δ/(1+Δ*(H/Δ))^n≤1/H^n := by
    have he : Δ*(H/Δ)=H := by field_simp
    rw [he]
    calc
      _ ≤ 1/(1+H)^n := div_le_div_of_nonneg_right ((one_div_le_one_div_of_le (by norm_num) (hH.trans hHD)).trans_eq (by norm_num)) (by positivity)
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hH0.le (by linarith) n)
  exact (add_le_add hnear htail).trans_eq (by ring)

lemma power_scale_hypotheses {κ δ T Δ x : ℝ} (hκ : 0<κ) (hκδ : κ≤δ)
    (hT : 1≤T) (hD : T^δ≤Δ) (hx : x≤Δ*T^(1-κ)) :
    1≤T^(κ/2) ∧ T^(κ/2)≤Δ ∧ x*(T^(κ/2))^2≤Δ*T := by
  have hT0 : 0<T := by linarith
  have hpow : (T^(κ/2))^2=T^κ := by rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hT0.le]; congr 1; ring
  refine ⟨Real.one_le_rpow hT (by linarith),
    (Real.rpow_le_rpow_of_exponent_le hT (by linarith)).trans hD,?_⟩
  rw [hpow]
  calc
    _ ≤ (Δ*T^(1-κ))*T^κ := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hT0.le _)
    _ = Δ*T := by rw [mul_assoc,← Real.rpow_add hT0]; norm_num

lemma exists_order (κ B : ℝ) (hκ : 0<κ) : ∃ n : ℕ, B+2≤(n : ℝ)*(κ/2) := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((B+2)/(κ/2))
  exact ⟨n,(div_le_iff₀ (by linarith : 0<κ/2)).mp hn⟩

lemma power_absorption {κ B T : ℝ} {n : ℕ} (hT : 1≤T) (hn : B+2≤(n : ℝ)*(κ/2)) :
    T^2/(T^(κ/2))^n≤T^(-B) := by
  have hT0 : 0<T := by linarith
  rw [← Real.rpow_natCast T 2,← Real.rpow_natCast (T^(κ/2)) n,
    ← Real.rpow_mul hT0.le,← Real.rpow_sub hT0]
  apply Real.rpow_le_rpow_of_exponent_le hT
  nlinarith

end DirichletWeylBound.ShortSmallScale
