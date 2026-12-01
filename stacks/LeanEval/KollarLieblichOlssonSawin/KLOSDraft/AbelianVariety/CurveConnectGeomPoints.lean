module

public import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
public import StacksFrontier.AlgebraicGeometry.Variety.ClosedPointFinrank
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingDivisorRationalPoints

set_option maxSynthPendingDepth 3

/-!
# Lifting `k`-points along a surjective morphism (helper for `curveJoined_of_prime`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.AV

variable {k : Type u} [Field k]

/-- A `k`-point of `N` over a given `k`-point of `Γ`, along a surjective `ν`. -/
theorem exists_point_lift_curve [IsAlgClosed k] {Γ N : Scheme.{u}} (s : Γ ⟶ Spec (CommRingCat.of k))
    [IsSeparated s] [LocallyOfFiniteType s] (ν : N ⟶ Γ) [Surjective ν]
    [LocallyOfFiniteType (ν ≫ s)] (x : Spec (CommRingCat.of k) ⟶ Γ) (hx : x ≫ s = 𝟙 _) :
    ∃ c : Spec (CommRingCat.of k) ⟶ N, c ≫ ν = x ∧ c ≫ ν ≫ s = 𝟙 _ := by
  set x₀ := x (IsLocalRing.closedPoint k) with hx₀
  have hcl : IsClosed ({x₀} : Set Γ) := (pointEquivClosedPoint s ⟨x, hx⟩).2
  have hF : IsClosed (ν ⁻¹' {x₀} : Set N) := hcl.preimage ν.continuous
  have hne : (ν ⁻¹' {x₀} : Set N).Nonempty := by
    obtain ⟨n, hn⟩ := Surjective.surj (f := ν) x₀
    exact ⟨n, hn⟩
  have : JacobsonSpace N := LocallyOfFiniteType.jacobsonSpace (ν ≫ s)
  obtain ⟨n, hnF, hncl⟩ := (jacobsonSpace_iff_locallyClosed.mp ‹_›) _ hne hF.isLocallyClosed
  have hncl : IsClosed ({n} : Set N) := hncl
  have hs : pointOfClosedPoint (ν ≫ s) n hncl ≫ ν ≫ s = 𝟙 _ :=
    pointOfClosedPoint_comp (ν ≫ s) n hncl
  refine ⟨pointOfClosedPoint (ν ≫ s) n hncl, ?_, hs⟩
  have hc : pointOfClosedPoint (ν ≫ s) n hncl ≫ ν ≫ s = 𝟙 _ := hs
  refine ext_of_apply_closedPoint_eq s (by simpa using hs) hx ?_
  change ν (pointOfClosedPoint (ν ≫ s) n hncl (IsLocalRing.closedPoint k)) = x₀
  erw [pointOfClosedPoint_apply]
  exact hnF

end KLOS.AV

end
