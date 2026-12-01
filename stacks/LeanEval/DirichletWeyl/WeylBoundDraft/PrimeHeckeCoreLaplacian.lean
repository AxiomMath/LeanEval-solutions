module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeAdjointCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmoothSeedLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeSymmetry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeCoreLaplacian
open WeightedGradientL2 WeightedTestForm CompactQuotientL2 EffectiveNebentypus
open scoped ComplexConjugate
variable (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hpq : p.Coprime q)

omit [NeZero q] in
lemma lap_adjointSeed (χ : DirichletCharacter ℂ q) (φ : SmoothSeed) :
    SmoothSeedLaplacian.lap (PrimeHeckeAdjointCore.seed p χ φ) =
      PrimeHeckeAdjointCore.seed p χ (SmoothSeedLaplacian.lap φ) := by
  change SmoothSeedLaplacian.linear (PrimeHeckeAdjointCore.seed p χ φ) = _
  simp only [PrimeHeckeAdjointCore.seed, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact SmoothSeedLaplacian.lap_transport _ _ φ

lemma adjoint_lapValue (χ : DirichletCharacter ℂ q) (φ : SmoothSeed) :
    (PrimeHeckeL2.operator p hpq χ).adjoint (lapValue (character χ) (norm_character χ) φ) =
      lapValue (character χ) (norm_character χ) (PrimeHeckeAdjointCore.seed p χ φ) := by
  rw [← SmoothSeedLaplacian.value_lap, PrimeHeckeAdjointCore.adjoint_value,
    ← lap_adjointSeed, SmoothSeedLaplacian.value_lap]

/-- Actual original compact seed for the symmetric character-twisted prime operator. -/
def seed (χ : DirichletCharacter ℂ q) (φ : SmoothSeed) : SmoothSeed :=
  conj (χ (p : ZMod q)) • PrimeHeckeAdjointCore.seed p χ φ

lemma twisted_eq_adjoint (χ : DirichletCharacter ℂ q) :
    OriginalPrimeHecke.twisted p hpq χ =
      conj (χ (p : ZMod q)) • (PrimeHeckeL2.operator p hpq χ).adjoint := by
  rw [← (PrimeHeckeSymmetry.twisted_selfAdjoint p hpq χ).adjoint_eq]
  change (ContinuousLinearMap.adjoint (χ (p : ZMod q) • PrimeHeckeL2.operator p hpq χ)) = _
  exact map_smulₛₗ _ _ _

lemma operator_value (χ : DirichletCharacter ℂ q) (φ : SmoothSeed) :
    OriginalPrimeHecke.twisted p hpq χ (value (character χ) (norm_character χ) φ) =
      value (character χ) (norm_character χ) (seed p χ φ) := by
  rw [twisted_eq_adjoint, smul_apply,
    PrimeHeckeAdjointCore.adjoint_value, seed, value_smul]

omit [NeZero q] in
lemma lap_seed (χ : DirichletCharacter ℂ q) (φ : SmoothSeed) :
    SmoothSeedLaplacian.lap (seed p χ φ) = seed p χ (SmoothSeedLaplacian.lap φ) := by
  rw [seed, SmoothSeedLaplacian.lap_smul, lap_adjointSeed]
  rfl

lemma operator_lapValue (χ : DirichletCharacter ℂ q) (φ : SmoothSeed) :
    OriginalPrimeHecke.twisted p hpq χ (lapValue (character χ) (norm_character χ) φ) =
      lapValue (character χ) (norm_character χ) (seed p χ φ) := by
  rw [← SmoothSeedLaplacian.value_lap, operator_value, ← lap_seed,
    SmoothSeedLaplacian.value_lap]

end DirichletWeylBound.PrimeHeckeCoreLaplacian
