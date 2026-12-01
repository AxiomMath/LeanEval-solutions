module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.NormalDepthTwo
public import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniStalks

set_option maxSynthPendingDepth 3

/-!
# Depth at closed points of a normal variety of dimension `≥ 2`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Bertini.Conn

/-- A normal integral scheme of finite type over a field `K` and of dimension `≥ 2` has depth
`≥ 2` at all closed points. -/
theorem two_le_depth_of_closed {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [IsNormal X] [IsIntegral X]
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    ∀ x : X, IsClosed ({x} : Set X) → (2 : ℕ∞) ≤ Module.depth (X.presheaf.stalk x)
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x) := by
  intro x hx
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine two_le_depth_stalk_of_two_le_ringKrullDim x ?_
  rw [← Stacks.Chow.topologicalKrullDim_eq_ringKrullDim_stalk_of_isClosed
    (C := Stacks.Chow.fieldChowSituation K) (fun _ _ => rfl) f (𝟙 X) x hx]
  exact hdim

end KLOS.Bertini.Conn

end
