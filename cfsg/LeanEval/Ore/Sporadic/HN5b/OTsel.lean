module

public import LeanEval.Ore.Sporadic.HN5b.OSel

/-! The 21 coordinates used for the lexicographic sort (all keys differ on them). -/

public section

namespace Om

@[expose] def Tsel (t : Nat) : Nat :=
  List.getD [0, 1, 2, 3, 4, 5, 27, 59, 34, 33, 101, 129, 58, 53, 54, 97, 40, 85, 9, 103, 11] t 0

@[expose] noncomputable def KcT (t : Nat) : Nat := KcF (Tsel t)

end Om
