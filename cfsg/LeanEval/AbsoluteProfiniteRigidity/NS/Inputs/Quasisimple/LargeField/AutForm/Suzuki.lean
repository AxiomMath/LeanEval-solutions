module

public import CFSG.RankThree.SteinbergR3ESuzukiFieldSplitting

/-!
# Aut-form for the Suzuki groups `²B₂(2^{2a+1})` (node `lf-autform`)

Corpus: `Suzuki_full_field_automorphism_splitting` (`Aut = Inn ⋊ field`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open CFSG.Blueprint
open CFSG.SignalizerFunctorTheorem.NearModels.Suzuki (szFieldAut)

/-- Standard automorphisms of the Suzuki group: field automorphisms (acting entrywise on `GL₄`). -/
@[expose] def suzukiStd (a : ℕ) (K : Type) [Field K] : Set (MulAut (suzukiGroup a K)) :=
  Set.range (szFieldAut a K)

theorem af_suzuki_std_form (a : ℕ) (ha : 1 ≤ a) (K : Type) [Field K]
    (hK : Nat.card K = 2 ^ (2 * a + 1)) (α : MulAut (suzukiGroup a K)) :
    ∃ γ ∈ suzukiStd a K, ∃ g : suzukiGroup a K, α = MulAut.conj g * γ := by
  obtain ⟨-, ⟨e, he⟩, -⟩ := CFSG.RankThree.Automorphisms.Suzuki_full_field_automorphism_splitting
    a ha K hK
  obtain ⟨⟨g, σ⟩, rfl⟩ := e.surjective α
  exact ⟨szFieldAut a K σ, ⟨σ, rfl⟩, g, he g σ⟩

end NikolovSegal.Quasisimple.LargeField.AutForm
