module

public section

namespace CFSG.LeanEval.Ore.J4Wit

/-- base words over `g5` are stored packed: the letter `l ∈ ±1..±5` is the character `chr (102 + l)` -/
@[expose] def unpackW (s : String) : List Int := s.toList.map fun c => (c.toNat : Int) - 102

end CFSG.LeanEval.Ore.J4Wit
