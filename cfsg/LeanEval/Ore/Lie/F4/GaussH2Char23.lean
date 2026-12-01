module

public import LeanEval.Ore.Lie.F4.GaussH2All

/-!
# H2′ in the exceptional characteristics (F4 char 2; G2 char 2, 3)

`UnitStr` fails exactly for F4 in characteristic 2 and G2 in characteristic 2, 3.  There the
first-order (Lie algebra) argument of `base_case`/`propagate` breaks (structure constants `2`, `3`
vanish), and H2′ needs a different proof (e.g. via the other root lengths / divided powers /
non-simple root moves).  These are the exact statements to be proved.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell

theorem h2_char2_F4 :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K → (2 : K) = 0 →
      ∀ g : adjointGroup Tag.F4 K, g ∉ Subgroup.center (adjointGroup Tag.F4 K) →
        bigCellDet (natMat Tag.F4 K (g.1 : Module.End K (RootModule Tag.F4 K))) ≠ 0 →
        ∃ (k : adjointGroup Tag.F4 K) (cm cp : Fin (nPos Tag.F4) → K)
          (a : Fin Tag.F4.rank → Kˣ),
          SimpleNe cp ∧ bigCellMat cm a cp =
            natMat Tag.F4 K ((k * g * k⁻¹ : adjointGroup Tag.F4 K).1 :
              Module.End K (RootModule Tag.F4 K)) := by
  obtain ⟨q, h⟩ := h2_main_all Tag.F4
  exact ⟨q, fun K _ _ hK _ => h K hK⟩

theorem h2_char23_G2 :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K → ((2 : K) = 0 ∨ (3 : K) = 0) →
      ∀ g : adjointGroup Tag.G2 K, g ∉ Subgroup.center (adjointGroup Tag.G2 K) →
        bigCellDet (natMat Tag.G2 K (g.1 : Module.End K (RootModule Tag.G2 K))) ≠ 0 →
        ∃ (k : adjointGroup Tag.G2 K) (cm cp : Fin (nPos Tag.G2) → K)
          (a : Fin Tag.G2.rank → Kˣ),
          SimpleNe cp ∧ bigCellMat cm a cp =
            natMat Tag.G2 K ((k * g * k⁻¹ : adjointGroup Tag.G2 K).1 :
              Module.End K (RootModule Tag.G2 K)) := by
  obtain ⟨q, h⟩ := h2_main_all Tag.G2
  exact ⟨q, fun K _ _ hK _ => h K hK⟩

end CFSG.LeanEval.Ore.Chev
