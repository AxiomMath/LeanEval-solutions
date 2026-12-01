module

public import LeanEval.Schreier.ChallengeDeps
public import LeanEval.Schreier.Main
public import Comparator.Solution

public section

open LeanEval.GroupTheory

theorem schreier_conjecture (S : Type) [Group S] [Fintype S] [IsSimpleGroup S] :
    Group.IsSolvable (MulAut S ⧸ (MulAut.conj : S →* MulAut S).range) :=
  CFSG.Applications.LeanEval.Schreier.outer_solvable CFSGComparator.classification.{0} S
