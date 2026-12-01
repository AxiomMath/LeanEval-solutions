module

public import LeanEval.Ore.Lie.TrialityD4.Cert2.Data

@[expose] public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Cert2

open CFSG.Quasithin CFSG.LieType.SeitzGeneration.ExcWideThree.D4TwF2Chain

/-- Coordinate `q` of a packed point. -/
def unp (r q : ℕ) : GF8 := GF8.ofNat' ((r >>> (3 * q)) &&& 7)

/-- Packed point `r` is mapped by generator `k` to packed point `t`, coordinatewise. -/
def rowOK (k r t : ℕ) : Bool :=
  (List.range 28).all fun q =>
    genR frobE 1 (GF8.ofNat' 2) (GF8.ofNat' 4) k (fun j => if j < 28 then unp r j else 0) q ==
      unp t q

def chkGo (k : ℕ) : List ℕ → List ℕ → Bool
  | r :: rs, j :: js => rowOK k r (rowsP.getD j 0) && chkGo k rs js
  | [], [] => true
  | _, _ => false

end CFSG.LeanEval.Ore.TrialityD4Cert2
