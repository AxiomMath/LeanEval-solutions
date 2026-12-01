module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingConsequences
public import StacksFrontier.Topology.Constructible.NoetherianNeighbourhood

set_option maxSynthPendingDepth 3

/-!
# Spreading out: a dense set of irreducible members contains a dense open set (L1)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

/-- The standing situation of the Bertini theorems attached to a linear system. -/
abbrev familyOf (V : LinSys f L) [FiniteDimensional k V] : Stacks.Bertini.FamilyDivisors.{u, u} where
  k := k
  V := V
  X := X
  toBase := f
  L := L
  ψ := V.subtype
  basis := Module.finBasis k V
  isInvertible := ‹_›

variable (V : LinSys f L) [FiniteDimensional k V]

/-- The parameter space `𝔸^r_k`. -/
abbrev paramBase : Scheme.{u} := 𝔸((familyOf f V).basisIndex; Spec (.of k))

/-- The universal member `Z_univ ⊂ 𝔸^r_X`. -/
abbrev univMember : Scheme.{u} := (familyOf f V).universalDivisor.subscheme

/-- The projection `Z_univ → 𝔸^r_k`. -/
def univProj : univMember f V ⟶ paramBase f V :=
  (familyOf f V).universalDivisor.subschemeι ≫ AffineSpace.map _ f

end KLOS.Bertini

end
