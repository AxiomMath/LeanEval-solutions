module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.ArrangementScheme
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-SHEAF setup: the big étale site, the object `X'`, the base point and a compactification

The scheme `X' = arrangementScheme (ZMod p)` over `𝔽_p` as an object of a big étale site, with a
geometric base point `x̄`, a compactification `j` (Nagata), and `k̄ = AlgebraicClosure (ZMod p)`.
Pattern: RamanujanPetersson `Geometric/Setup.lean`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.Sheaf

variable (p : ℕ) [Fact p.Prime]

/-- The coordinate ring of `T' = 𝔸¹ ∖ {0, 1}`: `𝔽_p[r][1/(r(r-1))]`. -/
abbrev tRing : Type := Localization.Away ((Polynomial.X : Polynomial (ZMod p)) * (Polynomial.X - 1))

/-- `T' = 𝔸¹ ∖ {0,1}` over `𝔽_p`. -/
abbrev tScheme : Scheme.{0} := Spec (.of (tRing p))

/-- The big étale site containing `X'` and `T'` (so that the Leray argument for `π : X' → T'`
takes place in the same site as the cohomology of `X'`). -/
abbrev xSite : BigEtaleSite.{0} :=
  BigEtaleSite.ofSet {arrangementScheme (ZMod p), tScheme p}

/-- `X'` as an object of `xSite p`. -/
abbrev xObj : (xSite p).Scheme :=
  ⟨arrangementScheme (ZMod p), BigEtaleSite.contains_ofSet _ (by simp)⟩

instance : IsNoetherian (arrangementScheme (ZMod p)) := by
  unfold arrangementScheme; infer_instance

instance : ConnectedSpace (arrangementScheme (ZMod p)) := inferInstance

/-- `#𝔽_p = p ^ 1`. -/
theorem card_zmod_eq : Fintype.card (ZMod p) = p ^ 1 := by simp

/-- A geometric base point of `X'`. -/
def xBase : GeometricPoint (arrangementScheme (ZMod p)) :=
  (arrangementScheme (ZMod p)).algClosedPoint (Classical.arbitrary _)

/-- A compactification of `X' → Spec 𝔽_p` (Nagata). -/
def xComp : CompactificationOf (Over.mk (arrangementStructure (ZMod p))) :=
  Classical.choice IsCofiltered.nonempty

end DirichletWeylBound.CharSum.Sheaf
