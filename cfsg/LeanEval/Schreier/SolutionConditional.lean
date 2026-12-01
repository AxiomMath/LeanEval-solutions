module

public import LeanEval.Schreier.ChallengeDeps
public import LeanEval.Schreier.Main

public section

open LeanEval.GroupTheory

theorem schreier_conjecture (hCFSG : TauCeti.ClassificationStatement.{0})
    (S : Type) [Group S] [Fintype S] [IsSimpleGroup S] :
    Group.IsSolvable (MulAut S ⧸ (MulAut.conj : S →* MulAut S).range) :=
  CFSG.Applications.LeanEval.Schreier.outer_solvable hCFSG S
