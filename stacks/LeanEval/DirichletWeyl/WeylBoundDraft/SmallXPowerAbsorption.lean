module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.SmallXPowerAbsorption
open Real

lemma conductor_le {q T γ : ℝ}(hq : 0<q)(hT : 1≤T)(hγ : 0<γ)(hhigh : q^γ≤T) :
    q*T≤T^(1+γ⁻¹) := by
  have hT0 : 0<T := by linarith
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) hhigh (inv_nonneg.mpr hγ.le)
  rw [←Real.rpow_mul hq.le,mul_inv_cancel₀ hγ.ne',Real.rpow_one] at hh
  calc
    q*T≤T^(γ⁻¹)*T := mul_le_mul_of_nonneg_right hh hT0.le
    _ =T^(1+γ⁻¹) := by rw [Real.rpow_add hT0,Real.rpow_one];ring

/-- A stated conductor polynomial is absorbed by choosing the true short-transform saving. -/
lemma absorb {q T γ L A : ℝ}(hq : 0<q)(hT : 1≤T)(hγ : 0<γ)(hhigh : q^γ≤T)
    (hL : 0≤L)(hA : 0≤A) :
    (q*T)^L*T^(-((L+A)*(1+γ⁻¹)))≤(q*T)^(-A) := by
  have hT0 : 0<T := by linarith
  have hQ : 0<q*T := mul_pos hq hT0
  have hb := Real.rpow_le_rpow hQ.le (conductor_le hq hT hγ hhigh) (add_nonneg hL hA)
  rw [←Real.rpow_mul hT0.le] at hb
  have hexp : (1+γ⁻¹)*(L+A)=(L+A)*(1+γ⁻¹) := mul_comm _ _
  rw [hexp] at hb
  have he : (q*T)^(-A)*(q*T)^(L+A)=(q*T)^L := by
    rw [←Real.rpow_add hQ]
    congr 1
    ring
  calc
    (q*T)^L*T^(-((L+A)*(1+γ⁻¹)))=
        ((q*T)^(-A)*(q*T)^(L+A))*T^(-((L+A)*(1+γ⁻¹))) := by rw [he]
    _ ≤ ((q*T)^(-A)*T^((L+A)*(1+γ⁻¹)))*T^(-((L+A)*(1+γ⁻¹))) := by gcongr
    _ = (q*T)^(-A) := by rw [mul_assoc,←Real.rpow_add hT0];simp

lemma threshold {q T γ K : ℝ}(hq : 1≤q)(hγ : 0≤γ)(hK : 1≤K)(hT : K*q^γ≤T) :
    K≤T ∧ q^γ≤T := by
  have hp := Real.one_le_rpow hq hγ
  constructor <;> nlinarith

end DirichletWeylBound.SmallXPowerAbsorption
