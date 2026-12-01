module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.InteriorShiftLoss

/-- Chosen before the conductor, height and all dyadic variables. -/
@[expose] def shift (ε L : ℝ) : ℝ := min (1/4) (ε/(2*(L+1)))

theorem shift_pos {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) : 0 < shift ε L := by
  unfold shift
  exact lt_min (by norm_num) (div_pos hε (by positivity))

theorem shift_lt_half (ε L : ℝ) : shift ε L < 1/2 :=
  (min_le_left _ _).trans_lt (by norm_num)

theorem shift_budget {ε L : ℝ} (hL : 0 ≤ L) : 2*shift ε L*(L+1) ≤ ε := by
  have h := min_le_right (1/4 : ℝ) (ε/(2*(L+1)))
  have hd : 0 < 2*(L+1) := by positivity
  have hh := (le_div_iff₀ hd).mp h
  dsimp [shift]
  nlinarith

/-- The only cost of an interior shift is a controlled power of the conductor parameter. -/
theorem power_loss {Q T x L δ ε : ℝ} (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    (hTQ : T ≤ Q) (hx : 0 < x) (hδ : 0 ≤ δ)
    (hxQ : Q^(-L) ≤ x) (hbudget : 2*δ*(L+1) ≤ ε) :
    x^(1-2*δ)*T^(1+2*δ) ≤ x*T*Q^ε := by
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hxpow : x^(-2*δ) ≤ Q^(2*L*δ) := by
    calc
      _ ≤ (Q^(-L))^(-2*δ) := Real.rpow_le_rpow_of_nonpos
        (Real.rpow_pos_of_pos hQ0 _) hxQ (by linarith)
      _ = _ := by rw [← Real.rpow_mul hQ0.le]; congr 1; ring
  have hTpow : T^(2*δ) ≤ Q^(2*δ) :=
    Real.rpow_le_rpow hT0.le hTQ (by positivity)
  calc
    _ = x*T*(x^(-2*δ)*T^(2*δ)) := by
      rw [show (1-2*δ:ℝ)=1+(-2*δ) by ring,Real.rpow_add hx,Real.rpow_add hT0]
      simp only [Real.rpow_one]
      ring
    _ ≤ x*T*(Q^(2*L*δ)*Q^(2*δ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hxpow hTpow (Real.rpow_nonneg hT0.le _) (Real.rpow_nonneg hQ0.le _))
        (mul_nonneg hx.le hT0.le)
    _ = x*T*Q^(2*δ*(L+1)) := by rw [← Real.rpow_add hQ0]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hQ hbudget) (mul_nonneg hx.le hT0.le)

theorem chosen_power_loss {ε L Q T x : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hTQ : T ≤ Q) (hx : 0 < x) (hxQ : Q^(-L) ≤ x) :
    x^(1-2*shift ε L)*T^(1+2*shift ε L) ≤ x*T*Q^ε :=
  power_loss hQ hT hTQ hx (shift_pos hε hL).le hxQ (shift_budget hL)

/-- The actual Bessel scale has the needed lower bound on a polynomial modulus range. -/
theorem bessel_scale_lower {Q N c L : ℝ} (hQ : 0 < Q) (hN : 1 ≤ N)
    (hc : 0 < c) (hcQ : c ≤ Q^L) :
    Q^(-L) ≤ 4*Real.pi*Real.sqrt N/c := by
  have hNsqrt : 1 ≤ Real.sqrt N := by
    simpa using Real.sqrt_le_sqrt hN
  have hnum : 1 ≤ 4*Real.pi*Real.sqrt N := by
    nlinarith [Real.pi_gt_three]
  rw [Real.rpow_neg hQ.le]
  calc
    _ ≤ c⁻¹ := inv_anti₀ hc hcQ
    _ ≤ _ := by rw [le_div_iff₀ hc]; simpa only [inv_mul_cancel₀ hc.ne'] using hnum

theorem dyadic_power_loss {ε q T N c : ℝ} (hε : 0 < ε) (hq : 1 ≤ q)
    (hT : 1 ≤ T) (hN : 1 ≤ N) (hc : 0 < c) (hcQ : c ≤ (q*T)^100) :
    (4*Real.pi*Real.sqrt N/c)^(1-2*shift ε 100)*T^(1+2*shift ε 100) ≤
      (4*Real.pi*Real.sqrt N/c)*T*(q*T)^ε := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hQ : 1 ≤ q*T := by nlinarith
  apply chosen_power_loss hε (by norm_num) hQ hT
  · nlinarith
  · positivity
  · apply bessel_scale_lower (zero_lt_one.trans_le hQ) hN hc
    simpa only [Real.rpow_ofNat] using hcQ

end DirichletWeylBound.InteriorShiftLoss
