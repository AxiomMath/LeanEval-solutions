module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierLargeQScale
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
open Real Finset
namespace DirichletWeylBound.CarrierGeometricScale

/-- The integration order can simultaneously exceed an arbitrary fixed summability order. -/
lemma exists_order_bound {θ : ℝ} (hθ : 0<θ) (M : ℝ) (k : ℕ) : ∃ n : ℕ,k≤n ∧
    ∀ Q T Δ X a : ℝ,1≤Q → 1≤T → 0≤Δ → 1≤X → 0≤a → Δ^2≤T → Q^θ≤T^2/X →
    (Δ/T+a*X/T^2)^n≤(1+a)^n*Q^(-M) := by
  obtain ⟨n,hn⟩ := CarrierLargeUScale.exists_order (by positivity : 0<θ/4) M
  refine ⟨max n k,le_max_right _ _,?_⟩
  intro Q T Δ X a hQ hT hΔ hX ha hDT hU
  obtain ⟨h₁,h₂⟩ := CarrierLargeQScale.gains hQ hT hΔ hX hθ.le hDT hU
  have hQ0 : 0<Q := by linarith
  have hn' : M≤(θ/4)*(max n k:ℕ) := hn.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast le_max_left n k) (by positivity))
  have hgain : Δ/T+a*X/T^2≤(1+a)*Q^(-θ/4) := by
    have hh := mul_le_mul_of_nonneg_left h₂ ha
    calc
      _ = Δ/T+a*(X/T^2) := by ring
      _ ≤ Q^(-θ/4)+a*Q^(-θ/4) := add_le_add h₁ hh
      _ = _ := by ring
  calc
    _ ≤ ((1+a)*Q^(-θ/4))^(max n k) := pow_le_pow_left₀ (by positivity) hgain _
    _ = (1+a)^(max n k)*Q^((-θ/4)*(max n k:ℕ)) := by
      rw [mul_pow,Real.rpow_mul hQ0.le,Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ (by nlinarith)) (by positivity)

lemma shell_power {R₀ R : ℝ} (hR₀ : 0<R₀) (hR : R₀≤R) {n : ℕ} (hn : 2≤n) :
    R*(R₀/R)^n≤R₀*(R₀/R) := by
  have hRp : 0<R := hR₀.trans_le hR
  have hratio : 0≤R₀/R := by positivity
  have hr : R₀/R≤1 := (div_le_one hRp).mpr hR
  calc
    _ ≤ R*(R₀/R)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hratio hr hn) hRp.le
    _ = _ := by field_simp

/-- The full genuine dyadic shell coefficient is summable with its original R₀ prefactor. -/
lemma shell_sum {R₀ : ℝ} (hR₀ : 0<R₀) {D : ℝ} (hD : 1≤D) {n : ℕ} (hn : 2≤n) (N : ℕ) :
    (∑k∈range N,(2*D*R₀*2^k)*(R₀/(2*D*R₀*2^k))^n)≤R₀/D := by
  have hDp : 0<D := by linarith
  have hpoint (k : ℕ) :
      (2*D*R₀*2^k)*(R₀/(2*D*R₀*2^k))^n≤(R₀/(2*D))*(1/(2:ℝ))^k := by
    have hk : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
    calc
      _ ≤ R₀*(R₀/(2*D*R₀*2^k)) := shell_power hR₀ (calc
        R₀ ≤ 2*D*R₀ := by nlinarith
        _ ≤ 2*D*R₀*2^k := le_mul_of_one_le_right (by positivity) hk) hn
      _ = _ := by rw [div_pow];field_simp;ring
  calc
    _ ≤ ∑k∈range N,(R₀/(2*D))*(1/(2:ℝ))^k := Finset.sum_le_sum (fun k _ => hpoint k)
    _ = (R₀/(2*D))*(∑k∈range N,(1/(2:ℝ))^k) := by rw [Finset.mul_sum]
    _ ≤ (R₀/(2*D))*2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
    _ = R₀/D := by ring

end DirichletWeylBound.CarrierGeometricScale
