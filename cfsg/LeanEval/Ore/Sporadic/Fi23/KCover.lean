module

public import LeanEval.Ore.Sporadic.Fi23.BigAsm
public import LeanEval.Ore.Sporadic.CertKitBig.SplitW

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open CFSG.LeanEval.Ore.CertKitBig Wit

/-- The class-scan certificate `HclsAt A k i` follows from checking the scan test on a family of chunks `cs` of the candidate list that covers the whole list. -/
theorem hclsAt_of_cover (A : Fin 97 → ℕ → List ℕ) (k : Fin 97) (i : ℕ) (cs : List (ℕ × ℕ))
    (hcov : coverOK cs ((cfgK k).Ts i (cfgK k).E.idC).length = true)
    (h : ∀ p ∈ cs, ((((cfgK k).Ts i (cfgK k).E.idC).drop p.1).take p.2).all ((cfgK k).clsT (A k) i) = true) :
    HclsAt A k i := by
  intro t ht
  exact (cfgK k).hcls_of_cover (A k) i cs hcov h t ht

end CFSG.LeanEval.Ore.Fi23S.Asm
