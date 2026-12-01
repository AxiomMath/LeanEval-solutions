module

public import LeanEval.Ore.Sporadic.B3B.NineOrb0All

public import LeanEval.Ore.Sporadic.B3B.NineReps

public section

namespace CFSG.LeanEval.Ore.B3B

theorem card_S_rep0 : Nat.card S = orbN0 * Nat.card (Subgroup.centralizer ({rep0} : Set S)) :=
  card_centralizer_of_cert rep0 repD0 rep0_rep orbTree0 orbN0 orbRi0 (by decide)
    orbRc0 (by decide +kernel) orb0_full

end CFSG.LeanEval.Ore.B3B
