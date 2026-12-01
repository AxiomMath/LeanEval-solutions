module

public import LeanEval.Ore.Sporadic.B3B.NineOrb2All

public import LeanEval.Ore.Sporadic.B3B.NineReps

public section

namespace CFSG.LeanEval.Ore.B3B

theorem card_S_rep2 : Nat.card S = orbN2 * Nat.card (Subgroup.centralizer ({rep2} : Set S)) :=
  card_centralizer_of_cert rep2 repD2 rep2_rep orbTree2 orbN2 orbRi2 (by decide)
    orbRc2 (by decide +kernel) orb2_full

end CFSG.LeanEval.Ore.B3B
