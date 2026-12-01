module

public import LeanEval.FiveTransitive.LieBXIso
public import LeanEval.FiveTransitive.LieBHeisGen

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.BX

open QuadraticMap Matrix

variable {K : Type} [Field K] {W : Type} [AddCommGroup W] [Module K W]

/-- **Characteristic-free abstract Heisenberg data** for the orthogonal group of `K² ⊕ W ⊕ K²`, given
that the Levi images lie in `Ω` and that proper subgroups of `SL(2,K)` have index `≥ Rr`. -/
theorem abs_heisDataX {p : ℕ} [Fact p.Prime] [CharP K p] [Fintype K] [Finite W] [Nontrivial W]
    (QW : QuadraticForm K W) (hnd : ∀ w : W, w ≠ 0 → ∃ w', polar QW w w' ≠ 0)
    {J : Type} (LD : LeviData QW J) (Rr : ℕ)
    (hSL : ∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K), H ≠ ⊤ → Rr ≤ H.index)
    (hφ : ∀ γ, phiT γ ∈ ⁅isoV2 QW, isoV2 QW⁆)
    (hψ : ∀ j γ, liftψ LD j γ ∈ ⁅isoV2 QW, isoV2 QW⁆) :
    Kgrp LD ≤ ⁅isoV2 QW, isoV2 QW⁆ ∧
      HeisData (Kgrp LD) (Eg QW) (Zg QW) (Nat.card K) (Nat.card W) Rr := by
  refine ⟨Kgrp_le_omega LD hnd hφ hψ, ?_⟩
  have hN := Kgrp_le_NormGood QW LD
  exact
    { ZE := Zg_le_Eg QW
      EK := Eg_le_Kgrp LD
      normE := fun k hk x hx => (hN hk).1 x hx
      normZ := fun k hk x hx => (hN hk).2.2.1 x hx
      cardZ := card_Zg QW
      cardE := by rw [card_Eg QW]; ring
      comm := fun a ha b hb => comm_mem_Zg QW ha hb
      central := fun e he z hz => Eg_comm_Zg QW he hz
      iso := fun Z0 hZ0 hne A hA hcomm => hiso_abs QW (p := p) hnd hZ0 hne hA hcomm
      irr := fun A hZA hAE hA => hirr_abs LD hZA hAE hA
      ovr := fun K' hEK hKg hne => hovr_abs QW Rr hSL LD hEK hKg hne }

end CFSG.Applications.LeanEval.FiveTransitive.BX
