module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.Volcano.Defs
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Quotient
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.EndRing
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Lower.FreeAction.Iso

set_option maxSynthPendingDepth 3

/-!
# Volcano: quotients by Frobenius-stable subgroups and the comparison of orders

Built on L-P3 (`exists_quotient`), L-P4a (`exists_endEmbedding`) and L-P5.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny Waterhouse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- `G ⊆ E_x(Ω)` is stable under all of `End_F(E_x)`. -/
def EndStable (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (G : AddSubgroup (GeomPt (shortW x.1 x.2))) : Prop :=
  ∀ α : EndF x, ∀ P ∈ G, act α P ∈ G

/-- **T0.** `End_F(E_x)`-stability implies stability under Frobenius (`π ∈ End_F`). -/
theorem frob_mem_of_endStable (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (G : AddSubgroup (GeomPt (shortW x.1 x.2))) (hG : EndStable x G) :
    ∀ P ∈ G, act (Isogeny.Hom.ofIsogeny
        (Isogeny.frobeniusIsogeny (shortW x.1 x.2).toAffine)) P ∈ G :=
  fun P hP => hG _ P hP

end RamanujanPetersson
