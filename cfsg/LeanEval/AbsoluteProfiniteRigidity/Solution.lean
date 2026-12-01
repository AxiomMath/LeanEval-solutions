module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps
public import Comparator.Solution
public import LeanEval.AbsoluteProfiniteRigidity.Main

open AbsoluteProfiniteRigidity
open Group Polynomial

universe u

set_option autoImplicit false

public section

theorem theorem_7_1 : ProfinitelyRigid (BianchiGroup 3) := by
  exact Submission.theorem_7_1_of_classification CFSGComparator.classification
