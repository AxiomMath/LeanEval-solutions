module

public import CFSG.Permutation.FiveTransitive.MinimalNormalFour
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

/-- The situation reached after the corpus reduction
`CFSG.FiveTransitive.MinimalNormalFour.existsUnique_nonabelian_simple_four_transitive_minimal_normal`:
`P` is a 5-transitive group of degree `≥ 81` not containing `Alt(X)`, and `N` is a normal subgroup
of `P` which is nonabelian simple, 4-transitive on `X`, and `P` embeds in `Aut N` by conjugation. -/
structure SocleSetup {X : Type} [Fintype X] [DecidableEq X] (P : Subgroup (Perm X))
    (N : Subgroup P) : Prop where
  normal : N.Normal
  card_ge : 81 ≤ Fintype.card X
  five : IsMultiplyPretransitive P X 5
  notAlt : ¬ alternatingGroup X ≤ P
  simple : IsSimpleGroup N
  nonabelian : ¬ IsMulCommutative N
  conj_injective : Function.Injective (@MulAut.conjNormal P _ N normal)
  three : IsMultiplyPretransitive N X 3
  four : IsMultiplyPretransitive N X 4

end CFSG.Applications.LeanEval.FiveTransitive
