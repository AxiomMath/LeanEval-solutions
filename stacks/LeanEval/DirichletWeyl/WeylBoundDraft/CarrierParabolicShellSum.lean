module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierGeometricScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierDyadicPartition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierParabolicShellSum
open Real

/-- Beyond the parabolic radius, the two remaining quadratic powers dominate a geometric shell tail. -/
lemma gain {X R r : ℝ}(hX : 0<X)(hR : 0<R)(hr : 0<r)(hquad : 1≤X*R^2) :
    r/(X*r^2)^2≤r*(R/r)^4 := by
  have hpow : 1≤(X*R^2)^2 := one_le_pow₀ hquad
  have he : r/(X*r^2)^2=(r*(R/r)^4)/(X*R^2)^2 := by field_simp
  rw [he]
  exact div_le_self (by positivity) hpow

/-- Uniform finite sum of the actual dyadic radii; no large-U premise is used. -/
lemma sum {X R D : ℝ}(hX : 0<X)(hR : 0<R)(hD : 1≤D)(hquad : 1≤X*R^2)(N : ℕ) :
    (∑i∈Finset.range N,CarrierDyadicPartition.radius (D*R) i/(X*(CarrierDyadicPartition.radius (D*R) i)^2)^2)≤R/D := by
  have hDp : 0<D := by linarith
  calc
    _ ≤ ∑i∈Finset.range N,CarrierDyadicPartition.radius (D*R) i*(R/CarrierDyadicPartition.radius (D*R) i)^4 := by
      apply Finset.sum_le_sum
      intro i _
      exact gain hX hR (by unfold CarrierDyadicPartition.radius;positivity) hquad
    _ ≤ R/D := by
      convert CarrierGeometricScale.shell_sum hR hD (by norm_num : 2≤(4:ℕ)) N using 1;
        simp only [CarrierDyadicPartition.radius,mul_assoc]

end DirichletWeylBound.CarrierParabolicShellSum
