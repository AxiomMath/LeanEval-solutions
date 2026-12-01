module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryHParameters
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.StationaryWideNormalization
open Real

/-- Principal scale bound for the enlarged center box required by the smooth stationary partition. -/
theorem principal_bound {Q H C P T η c e : ℝ} (hQ : 0 < Q) (hH : 0 < H)
    (_hC : 0 ≤ C) (hP : 0 ≤ P) (_hT : 0 ≤ T)
    (hCH : C ≤ H) (hPH : P ≤ 4096*H) (hHup : H ≤ Q^2*T^2*Q^η) :
    T^2*(C*P/Q)*Q^(c+e)/(Q*H) ≤ 4096*T^4*Q^(η+c+e) := by
  have hPup : P ≤ 4096*(Q^2*T^2*Q^η) := hPH.trans (mul_le_mul_of_nonneg_left hHup (by norm_num))
  have hratio : C/H ≤ 1 := (div_le_one hH).mpr hCH
  calc
    _ = T^2*(C/H)*P/Q^2*Q^(c+e) := by field_simp
    _ ≤ T^2*1*(4096*(Q^2*T^2*Q^η))/Q^2*Q^(c+e) := by gcongr
    _ = 4096*T^4*(Q^η*Q^(c+e)) := by field_simp
    _ = _ := by rw [← Real.rpow_add hQ]; congr 2; ring

/-- The enlarged frequency-center box costs only the fixed constant 4160; all conductor losses remain explicit. -/
theorem bound {Q H C P T L δ η c e ε : ℝ} (hQ : 1 ≤ Q) (hH : 0 < H)
    (hC : 0 < C) (hP : 0 < P) (hT : 1 ≤ T) (hδ : 0 ≤ δ)
    (hCH : C ≤ H) (hPH : P ≤ 4096*H) (hHup : H ≤ Q^2*T^2*Q^η)
    (hSup : C*P/Q ≤ Q^(4*L)) (hprincipal : η+c+e ≤ ε) (hnonprincipal : 4*L*δ+e ≤ ε) :
    (C^2*T^2/H)*((C*P/Q)*Q^(c+e)+(C*P/Q)^(1/2+δ)*Q^(3/2+e))/(Q*C^2) ≤
      4160*T^4*Q^ε := by
  have hQ0 : 0 < Q := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hS : 0 < C*P/Q := by positivity
  have hSQ : (C*P/Q)*Q ≤ 4096*H^2 := by
    rw [div_mul_cancel₀ _ hQ0.ne']
    calc
      _ ≤ H*(4096*H) := mul_le_mul hCH hPH hP.le hH.le
      _ = _ := by ring
  have hp := principal_bound (c := c) (e := e) hQ0 hH hC.le hP.le hT0 hCH hPH hHup
  have hSQwide : (C*P/Q)*Q ≤ 64*(8*H)^2 := by nlinarith [hSQ]
  have hn0 := StationaryHParameters.nonprincipal_bound (e := e) hQ (show 0<8*H by positivity) hS hδ hSQwide hSup
  have hn : (C*P/Q)^(1/2+δ)*Q^(1/2+e)/H ≤ 64*Q^(4*L*δ+e) := by
    calc
      _ = 8*((C*P/Q)^(1/2+δ)*Q^(1/2+e)/(8*H)) := by ring
      _ ≤ 8*(8*Q^(4*L*δ+e)) := mul_le_mul_of_nonneg_left hn0 (by norm_num)
      _ = _ := by ring
  have hT24 : T^2 ≤ T^4 := pow_le_pow_right₀ hT (by norm_num)
  calc
    _ = T^2*(C*P/Q)*Q^(c+e)/(Q*H)+
        T^2*((C*P/Q)^(1/2+δ)*Q^(1/2+e)/H) := by
      rw [show (3/2+e:ℝ)=1+(1/2+e) by ring, Real.rpow_add hQ0 1 (1/2+e),Real.rpow_one]
      field_simp
    _ ≤ 4096*T^4*Q^(η+c+e)+T^2*(64*Q^(4*L*δ+e)) :=
      add_le_add hp (mul_le_mul_of_nonneg_left hn (sq_nonneg T))
    _ ≤ 4096*T^4*Q^ε+T^4*(64*Q^ε) := by
      gcongr
    _ = _ := by ring

end DirichletWeylBound.StationaryWideNormalization
