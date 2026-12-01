module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegreeTwist
public import StacksFrontier.AlgebraicGeometry.InvertibleClasses.Basic
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic

set_option maxSynthPendingDepth 3

/-!
# Degree of `tensorPowModule`

On a proper scheme `Y` of dimension `≤ 1` over a field `k`, `deg (N^{⊗ n}) = n · deg N` for the
tensor powers `Stacks.Ample.tensorPowModule` (`n : ℕ`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.S893

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [IsProper g]

theorem invertibleCurveDegree_tensorPowModule_natCast (hdim : topologicalKrullDim Y ≤ 1)
    (N : Y.Modules) [Stacks.Ample.IsInvertibleModule Y N] (n : ℕ) :
    invertibleCurveDegree k g hdim (Stacks.Ample.tensorPowModule Y N (n : ℤ)) =
      (n : ℤ) * invertibleCurveDegree k g hdim N := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact invertibleCurveDegree_eq_zero_of_iso_unit k g hdim _
      (Stacks.Ample.tensorPowModuleZeroIso Y N)
  | succ n ih =>
    have e := Stacks.Ample.tensorPowModuleAddIso Y N (n : ℤ) 1
    have h1 := invertibleCurveDegree_eq_of_iso k g hdim e
    have h2 := invertibleCurveDegree_tensorSheaf_eq_add k g hdim
      (Stacks.Ample.tensorPowModule Y N (n : ℤ)) (Stacks.Ample.tensorPowModule Y N 1)
    have h3 := invertibleCurveDegree_eq_of_iso k g hdim
      (Stacks.Ample.tensorPowModuleOneIso Y N)
    push_cast
    rw [← h1, h2, ih, h3]
    ring

end KLOS.S893

end
