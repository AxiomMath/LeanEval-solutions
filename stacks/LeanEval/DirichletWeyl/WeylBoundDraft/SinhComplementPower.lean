module

import LeanEval.DirichletWeyl.WeylBoundDraft.SpatialComplementPower
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhResonanceKernel

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.SinhComplementPower

/-- Extra spatial integrations by parts give a genuinely integrable kernel outside the nearzero radius. -/
lemma envelope (N : ℕ){R z F : ℝ}(hR : 1≤R)(hz : 1≤z)(hF : R*z≤F) :
    (1/F)^(N+3)≤4*R^(-((N+1:ℕ):ℝ))*SinhResonanceKernel.kernel z := by
  calc
    _ ≤ R^(-((N+1:ℕ):ℝ))*z^(-3/2:ℝ) := SpatialComplementPower.envelope (N+1) hR hz hF
    _ ≤ R^(-((N+1:ℕ):ℝ))*(4*SinhResonanceKernel.kernel z) :=
      mul_le_mul_of_nonneg_left (SinhResonanceKernel.large hz) (by positivity)
    _ = _ := by ring

/-- Integrating the scaled kernel consumes precisely one power of the cutoff radius. -/
lemma radius_cancel (N : ℕ){R : ℝ}(hR : 0<R) :
    R^(-((N+1:ℕ):ℝ))*R=R^(-(N:ℝ)) := by
  rw [show -((N+1:ℕ):ℝ)=-(N:ℝ)-1 by push_cast;ring,Real.rpow_sub hR,Real.rpow_one]
  field_simp

end DirichletWeylBound.SinhComplementPower
