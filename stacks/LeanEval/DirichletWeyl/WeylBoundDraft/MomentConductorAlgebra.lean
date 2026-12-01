module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.MomentConductorAlgebra

/-- Exact conductor and height powers when a density transfer is composed with a moment bound. -/
theorem combine {q T k : ℝ} (hq : 0<q) (hT : 0<T) (hk : 0≤k) (C A θ B : ℝ) :
    C*q*(q*(k*T))^θ*(A*q^θ*T^B)=(C*k^θ*A)*q^(1+2*θ)*T^(B+θ) := by
  rw [Real.mul_rpow hq.le (mul_nonneg hk hT.le),Real.mul_rpow hk hT.le]
  simp only [show 1+2*θ=1+(θ+θ) by ring,Real.rpow_add hq,Real.rpow_add hT,Real.rpow_one]
  ring

end DirichletWeylBound.MomentConductorAlgebra
