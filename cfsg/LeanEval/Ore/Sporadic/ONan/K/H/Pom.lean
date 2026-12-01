module

public import LeanEval.Ore.Sporadic.ONan.K.Chunk
public import LeanEval.Ore.Sporadic.ONan.K.H.Omega

/-! # O'N: the 6384-line orbit

Packages the data of `Omega` as the `Pre` structure `Pom`.
-/

public section

namespace CFSG.LeanEval.Ore.ONK

/-- the 6384-line orbit -/
@[expose] def Pom : Pre := ⟨6384, XSd, TAd, TBd, wAd, wBd⟩

end CFSG.LeanEval.Ore.ONK
