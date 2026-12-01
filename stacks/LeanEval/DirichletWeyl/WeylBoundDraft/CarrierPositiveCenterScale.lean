module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierGeometricScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real
namespace DirichletWeylBound.CarrierPositiveCenterScale

/-- A fixed positive lower bound on the Gaussian center suffices; center>=1 is unnecessary. -/
lemma gains {Q T Δ X θ c : ℝ} (hQ : 1≤Q) (hT : 1≤T) (hΔ : 0≤Δ)
    (hc : 0<c) (hc1 : c≤1) (hX : c≤X) (hθ : 0≤θ) (hDT : Δ^2≤T) (hU : Q^θ≤T^2/X) :
    Δ/T≤c⁻¹*Q^(-θ/4) ∧ X/T^2≤Q^(-θ/4) := by
  have hQ0 : 0<Q := by linarith
  have hT0 : 0<T := by linarith
  have hX0 : 0<X := hc.trans_le hX
  have hp : Q^θ*X≤T^2 := (le_div_iff₀ hX0).mp hU
  have hp0 : 0<Q^θ := Real.rpow_pos_of_pos hQ0 _
  have hqhalf : (Q^(θ/2))^2=Q^θ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hQ0.le]
    congr 1
    ring
  have hcpow : c^2*Q^θ≤T^2 := by
    calc
      _ ≤ c*Q^θ := mul_le_mul_of_nonneg_right (by nlinarith : c^2≤c) hp0.le
      _ ≤ X*Q^θ := mul_le_mul_of_nonneg_right hX hp0.le
      _ ≤ T^2 := by simpa only [mul_comm] using hp
  have ht : c*Q^(θ/2)≤T := by nlinarith [Real.rpow_pos_of_pos hQ0 (θ/2)]
  have hsqrt : (T^(1/2:ℝ))^2=T := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hT0.le]
    norm_num
  have hd : Δ≤T^(1/2:ℝ) := by nlinarith [Real.rpow_pos_of_pos hT0 (1/2:ℝ)]
  have he : T^(-1/2:ℝ)*T=T^(1/2:ℝ) := by
    calc
      _ = T^(-1/2:ℝ)*T^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hT0];norm_num
  constructor
  · calc
      Δ/T ≤ T^(-1/2:ℝ) := (div_le_iff₀ hT0).mpr (by rw [he];exact hd)
      _ ≤ (c*Q^(θ/2))^(-1/2:ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) ht (by norm_num)
      _ = c^(-1/2:ℝ)*Q^(-θ/4) := by rw [Real.mul_rpow hc.le (by positivity),←Real.rpow_mul hQ0.le];congr 2;ring
      _ ≤ c⁻¹*Q^(-θ/4) := by
        gcongr
        rw [←Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hc hc1 (by norm_num)
  · calc
      X/T^2 ≤ 1/Q^θ := (div_le_div_iff₀ (sq_pos_of_pos hT0) hp0).mpr (by simpa only [mul_one,mul_comm] using hp)
      _ = Q^(-θ) := by rw [Real.rpow_neg hQ0.le,one_div]
      _ ≤ Q^(-θ/4) := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

lemma exists_order_bound {θ c : ℝ} (hθ : 0<θ) (hc : 0<c) (hc1 : c≤1) (M : ℝ) (k : ℕ) :
    ∃n : ℕ,k≤n ∧ ∀Q T Δ X a : ℝ,1≤Q → 1≤T → 0≤Δ → c≤X → 0≤a → Δ^2≤T → Q^θ≤T^2/X →
    (Δ/T+a*X/T^2)^n≤(c⁻¹+a)^n*Q^(-M) := by
  obtain ⟨n,hn⟩ := CarrierLargeUScale.exists_order (by positivity : 0<θ/4) M
  refine ⟨max n k,le_max_right _ _,?_⟩
  intro Q T Δ X a hQ hT hΔ hX ha hDT hU
  have hXp : 0<X := hc.trans_le hX
  obtain ⟨h₁,h₂⟩ := gains hQ hT hΔ hc hc1 hX hθ.le hDT hU
  have hQ0 : 0<Q := by linarith
  have hn' : M≤(θ/4)*(max n k:ℕ) := hn.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast le_max_left n k) (by positivity))
  have hgain : Δ/T+a*X/T^2≤(c⁻¹+a)*Q^(-θ/4) := by
    calc
      _ = Δ/T+a*(X/T^2) := by ring
      _ ≤ c⁻¹*Q^(-θ/4)+a*Q^(-θ/4) := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ha)
      _ = _ := by ring
  calc
    _ ≤ ((c⁻¹+a)*Q^(-θ/4))^(max n k) := pow_le_pow_left₀ (by positivity) hgain _
    _ = (c⁻¹+a)^(max n k)*Q^((-θ/4)*(max n k:ℕ)) := by
      rw [mul_pow,Real.rpow_mul hQ0.le,Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ (by nlinarith)) (by positivity)

end DirichletWeylBound.CarrierPositiveCenterScale
