module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.Setup
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.SetupLemmas.PadicComplex

set_option maxSynthPendingDepth 3

/-!
# Node G-EMB: an embedding `ℚ_ℓ → ℂ`

Copy `Stacks.EtaleCohomology.Padic.nonempty_ringHom_complex` from
`Weil/WeilDraft/AlgebraicGeometry/EtaleCohomology/Duality/TopDegreeFrobenius.lean` (and what it uses from
`Weil/WeilDraft/FieldTheory/IsAlgClosed/Classification.lean`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- **Node G-EMB.** -/
theorem nonempty_padic_ringHom_complex (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (ℚ_[ℓ] →+* ℂ) :=
  let ⟨ι, _⟩ := RingHom.exists_comp_algebraMap_eq_of_countable (K := ℚ) (L := ℚ_[ℓ])
    (Padic.cardinalMk_le_continuum ℓ) (Rat.castHom ℂ)
  ⟨ι⟩

end RamanujanPetersson
