module

public import CFSG.SignalizerFunctorTheorem.CatalogBridge.SmallReeWard

/-!
# Aut-form for the small Ree groups `²G₂(3^{2a+1})` (node `lf-autform`)

Corpus: `smallReeOuterIsField` (`Aut = Inn · field`), carrier `ReeTag.G2.reeGamma K a`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open CFSG.LieType.Ree

/-- Standard automorphisms of `²G₂(K)`: field automorphisms. -/
@[expose] noncomputable def reeG2Std (K : Type) [Field K] [Finite K] [CharP K ReeTag.G2.prime] (a : ℕ) :
    Set (MulAut (ReeTag.G2.reeGamma K a)) :=
  Set.range (ReeTag.G2.reeGammaFieldAut K a)

theorem af_reeG2_std_form (a : ℕ) (ha : 1 ≤ a) (K : Type) [Field K] [Finite K]
    [CharP K ReeTag.G2.prime] (hK : Nat.card K = 3 ^ (2 * a + 1))
    (α : MulAut (ReeTag.G2.reeGamma K a)) :
    ∃ γ ∈ reeG2Std K a, ∃ g : ReeTag.G2.reeGamma K a, α = MulAut.conj g * γ := by
  obtain ⟨g, τ, h⟩ := CFSG.SignalizerFunctorTheorem.CatalogBridge.smallReeOuterIsField a ha K hK α
  exact ⟨_, ⟨τ, rfl⟩, g, h⟩

end NikolovSegal.Quasisimple.LargeField.AutForm
