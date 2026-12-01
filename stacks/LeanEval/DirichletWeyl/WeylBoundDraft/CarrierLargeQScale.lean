module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierLargeUScale
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.CarrierLargeQScale

/-- Large U controls the height itself; both true IBP gains therefore save a fixed power of Q. -/
lemma gains {Q T Δ X θ : ℝ} (hQ : 1≤Q) (hT : 1≤T) (hΔ : 0≤Δ) (hX : 1≤X)
    (hθ : 0≤θ) (hDT : Δ^2≤T) (hU : Q^θ≤T^2/X) :
    Δ/T≤Q^(-θ/4) ∧ X/T^2≤Q^(-θ/4) := by
  have hQ0 : 0<Q := by linarith
  have hT0 : 0<T := by linarith
  have hX0 : 0<X := by linarith
  have hp : Q^θ*X≤T^2 := (le_div_iff₀ hX0).mp hU
  have hp0 : 0<Q^θ := Real.rpow_pos_of_pos hQ0 _
  have hQT : Q^θ≤T^2 := by nlinarith
  have hqhalf : (Q^(θ/2))^2=Q^θ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hQ0.le]
    congr 1
    ring
  have ht : Q^(θ/2)≤T := by nlinarith [Real.rpow_pos_of_pos hQ0 (θ/2)]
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
      _ ≤ (Q^(θ/2))^(-1/2:ℝ) := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hQ0 _) ht (by norm_num)
      _ = Q^(-θ/4) := by rw [←Real.rpow_mul hQ0.le];congr 1;ring
  · calc
      X/T^2 ≤ 1/Q^θ := (div_le_div_iff₀ (sq_pos_of_pos hT0) hp0).mpr (by simpa only [mul_one,mul_comm] using hp)
      _ = Q^(-θ) := by rw [Real.rpow_neg hQ0.le,one_div]
      _ ≤ Q^(-θ/4) := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)

/-- Any requested Q-saving follows from enough genuine integrations by parts. -/
lemma exists_order_bound {θ : ℝ} (hθ : 0<θ) (M : ℝ) : ∃ n : ℕ,
    ∀ Q T Δ X : ℝ, 1≤Q → 1≤T → 0≤Δ → 1≤X → Δ^2≤T → Q^θ≤T^2/X →
    (Δ/T+X/T^2)^n≤2^n*Q^(-M) := by
  obtain ⟨n,hn⟩ := CarrierLargeUScale.exists_order (by positivity : 0<θ/4) M
  refine ⟨n,?_⟩
  intro Q T Δ X hQ hT hΔ hX hDT hU
  obtain ⟨h₁,h₂⟩ := gains hQ hT hΔ hX hθ.le hDT hU
  have hQ0 : 0<Q := by linarith
  calc
    _ ≤ (2*Q^(-θ/4))^n := pow_le_pow_left₀ (by positivity) (by linarith) n
    _ = 2^n*Q^((-θ/4)*(n:ℝ)) := by rw [mul_pow,Real.rpow_mul hQ0.le,Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ (by nlinarith)) (by positivity)

end DirichletWeylBound.CarrierLargeQScale
