import LeanEval.Schreier.ChallengeDeps
import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

open LeanEval.GroupTheory

theorem schreier_conjecture (hCFSG : TauCeti.ClassificationStatement.{0})
    (S : Type) [Group S] [Fintype S] [IsSimpleGroup S] :
    Group.IsSolvable (MulAut S ⧸ (MulAut.conj : S →* MulAut S).range) := by
  sorry
