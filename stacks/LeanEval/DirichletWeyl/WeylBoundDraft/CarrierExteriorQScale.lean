module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierLargeUScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSpectrumScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real
namespace DirichletWeylBound.CarrierExteriorQScale

/-- Fixed positive width exponent absorbs every finite physical-frequency loss. -/
lemma exists_order {ε : ℝ} (hε : 0<ε) (A : ℝ) : ∃M : ℕ,
    ∀ {Q Δ B δ x : ℝ},1≤Q → 0<Δ → 0≤B → 0<δ → Q^ε≤Δ → |x|≤B*Q^2 →
    (1+|x|)^9/(Δ*δ)^M≤((B+1)^9/δ^M)*Q^(-(A+1)) := by
  obtain ⟨M,hM⟩ := CarrierLargeUScale.exists_order hε (A+19)
  refine ⟨M,?_⟩
  intro Q Δ B δ x hQ hΔ hB hδ hwidth hx
  have hQ0 : 0<Q := by linarith
  have hpoly : (1+|x|)^9≤(B+1)^9*Q^(18:ℕ) := by
    have hQ2 : 1≤Q^2 := one_le_pow₀ hQ
    have hh : 1+|x|≤(B+1)*Q^2 := by nlinarith
    calc
      _ ≤ ((B+1)*Q^2)^9 := by gcongr
      _ = _ := by rw [mul_pow,←pow_mul]
  have hinv : (Δ^M)⁻¹≤Q^(-ε*(M:ℝ)) := by
    have hh := one_div_le_one_div_of_le (pow_pos (Real.rpow_pos_of_pos hQ0 ε) M)
      (pow_le_pow_left₀ (Real.rpow_pos_of_pos hQ0 ε).le hwidth M)
    rw [one_div,one_div] at hh
    apply hh.trans_eq
    rw [Real.rpow_mul hQ0.le,Real.rpow_natCast,Real.rpow_neg hQ0.le,inv_pow]
  calc
    _ = ((1+|x|)^9*(Δ^M)⁻¹)/δ^M := by rw [mul_pow];ring
    _ ≤ (((B+1)^9*Q^(18:ℕ))*Q^(-ε*(M:ℝ)))/δ^M := by gcongr
    _ = ((B+1)^9/δ^M)*(Q^(18:ℝ)*Q^(-ε*(M:ℝ))) := by norm_num;ring
    _ = ((B+1)^9/δ^M)*Q^((18:ℝ)-ε*(M:ℝ)) := by
      rw [←Real.rpow_add hQ0]
      congr 2
      ring
    _ ≤ _ := by gcongr;linarith

/-- Large U at least one and T≤Q retain a lower bound for the true natural scale T/X. -/
lemma natural_scale {Q T X : ℝ} (hQ : 0<Q) (hT : 0<T) (hX : 0<X)
    (hTQ : T≤Q) (hU : 1≤T^2/X) : Q^(-1:ℝ)≤T/X := by
  have hXsq : X≤T^2 := by have := (le_div_iff₀ hX).mp hU;simpa using this
  rw [Real.rpow_neg_one]
  rw [←one_div]
  apply (div_le_div_iff₀ hQ hX).mpr
  nlinarith

end DirichletWeylBound.CarrierExteriorQScale
