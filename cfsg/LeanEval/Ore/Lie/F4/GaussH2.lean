module

public import LeanEval.Ore.Lie.F4.GaussH2All
public import LeanEval.Ore.Lie.F4.GaussH2Cell
public import LeanEval.Ore.Lie.F4.GaussH2Char23
public import LeanEval.Ore.Lie.F4.GaussH2Str
public import LeanEval.Ore.Lie.F4.GaussH2Bounds

/-!
# H2′ assembly (proved in every characteristic; `UnitStr` no longer needed)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

theorem h2_unit_explicit (τ : Tag) :
    ∀ (K : Type) [Field K] [Finite K], 7 ≤ Nat.card K → UnitStr τ K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0 →
        ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
          SimpleNe cp ∧ bigCellMat cm a cp =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) :=
  fun K _ _ hK _ => h2_all_explicit τ K hK

theorem h2_main_unit (τ : Tag) :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K → UnitStr τ K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0 →
        ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
          SimpleNe cp ∧ bigCellMat cm a cp =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) :=
  ⟨7, fun K _ _ hK hU => h2_unit_explicit τ K hK hU⟩

theorem h2_main (τ : Tag) :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0 →
        ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
          SimpleNe cp ∧ bigCellMat cm a cp =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) :=
  h2_main_all τ

end CFSG.LeanEval.Ore.Chev
