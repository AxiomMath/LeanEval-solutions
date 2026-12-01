module

public import LeanEval.Ore.Sporadic.B3B.NineOrb3All

public import LeanEval.Ore.Sporadic.B3B.NineReps

public section

namespace CFSG.LeanEval.Ore.B3B

theorem card_S_rep3 : Nat.card S = orbN3 * Nat.card (Subgroup.centralizer ({rep3} : Set S)) :=
  card_centralizer_of_cert rep3 repD3 rep3_rep orbTree3 orbN3 orbRi3 (by decide)
    orbRc3 (by decide +kernel) orb3_full

end CFSG.LeanEval.Ore.B3B
