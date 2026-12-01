module

public import LeanEval.Ore.Sporadic.B3B.NineOrb1All

public import LeanEval.Ore.Sporadic.B3B.NineReps

public section

namespace CFSG.LeanEval.Ore.B3B

theorem card_S_rep1 : Nat.card S = orbN1 * Nat.card (Subgroup.centralizer ({rep1} : Set S)) :=
  card_centralizer_of_cert rep1 repD1 rep1_rep orbTree1 orbN1 orbRi1 (by decide)
    orbRc1 (by decide +kernel) orb1_full

end CFSG.LeanEval.Ore.B3B
