module

public import LeanEval.FiveTransitive.LieBIso
public import LeanEval.FiveTransitive.LieBHeisGen

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.BV

open QuadraticMap Matrix

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

/-- **Abstract Heisenberg data** for the orthogonal group of `K² ⊕ W ⊕ K²`. -/
theorem abs_heisData {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype K] [Finite W] [Nontrivial W]
    (QW : QuadraticForm K W) (hK : (2 : K) ≠ 0) (hnd : ∀ w : W, w ≠ 0 → ∃ w', polar QW w w' ≠ 0)
    {m : ℕ} (LD : LeviData QW m) :
    Kgrp hK LD ≤ ⁅isoV2 QW, isoV2 QW⁆ ∧
      HeisData (Kgrp hK LD) (Eg QW hK) (Zg QW hK) (Nat.card K) (Nat.card W)
        ((Fintype.card K + 1) / 2) := by
  refine ⟨Kgrp_le_omega hK LD hnd, ?_⟩
  have hN := Kgrp_le_NormGood QW hK LD
  exact
    { ZE := Zg_le_Eg QW hK
      EK := Eg_le_Kgrp hK LD
      normE := fun k hk x hx => (hN hk).1 x hx
      normZ := fun k hk x hx => (hN hk).2.2.1 x hx
      cardZ := card_Zg QW hK
      cardE := by rw [card_Eg QW hK]; ring
      comm := fun a ha b hb => comm_mem_Zg QW hK ha hb
      central := fun e he z hz => Eg_comm_Zg QW hK he hz
      iso := fun Z0 hZ0 hne A hA hcomm => hiso_abs QW hK (p := p) hnd hZ0 hne hA hcomm
      irr := fun A hZA hAE hA => hirr_abs hK LD hZA hAE hA
      ovr := fun K' hEK hKg hne => by
        have := hovr_abs QW hK LD hEK hKg hne
        omega }

end CFSG.Applications.LeanEval.FiveTransitive.BV
