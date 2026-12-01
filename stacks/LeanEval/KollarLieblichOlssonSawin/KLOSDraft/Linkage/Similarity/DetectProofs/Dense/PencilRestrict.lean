module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Step (2) of 8.5.12: uniform surjectivity of the restriction `Γ(X, A^{m₁}) → Γ(S, A^{m₁}|_S)`

`KLOS.Serre.exists_surjective_resSec` gives surjectivity for `m₁ ≥ M₀(S)` for each *fixed* closed
subscheme `S`; the pencil step needs a bound `M₁` independent of the general surface `S = Z(s')`
(`M₁` is fixed before the dense set `T` of `s'`).  For a complete intersection `S` of `X` that is
CM-along-`S` the Koszul complex gives the uniform bound from Serre vanishing on `X` alone.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

/-- **Leaf (Koszul + Serre vanishing, uniform in `s'`).**  For `m' : Fin c → ℕ` there is `M₁` such
that for every `s'` with a good model `ι : Zs ⟶ X` (so `ι.ker = ciIdeal`, `X` CM along `Zs`,
`dim X = c + 2`, `dim Zs = 2`) and every `m₁ ≥ M₁` the restriction
`Γ(X, A^{m₁}) → Γ(Zs, ι^* A^{m₁})` is surjective.

Proof: along `Zs` the `c` sections `s'_j` form a regular sequence (X CM, `ht = c = codim`), and off
`Zs` they generate the unit ideal; so the Koszul complex
`0 → ⋀^c E^∨ → … → E^∨ → 𝒪_X → ι_*𝒪_Zs → 0`, `E = ⊕ A^{m'_j}`, is exact.  Tensoring with `A^{m₁}`
and splitting into short exact sequences, `H¹(X, ℐ_{Zs} ⊗ A^{m₁}) = 0` as soon as
`H^i(X, A^{m₁ - m'_J}) = 0` for `i = 1..c` and all `J ⊆ Fin c` with `|J| = i`
(`m'_J = Σ_{j∈J} m'_j`); by Serre vanishing this holds for `m₁ ≥ N_Serre + Σ_j m'_j`, which only
depends on `m'`.  Then `H⁰(A^{m₁}) → H⁰(A^{m₁}|_{Zs})` is onto by the long exact sequence. -/
theorem restrict_surj (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (m' : Fin c → ℕ) :
    ∃ M₁ : ℕ, ∀ (xs : Finset (CodimOne X)) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))
      (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
      [IsClosedImmersion ι], CIWit f ι A m' s' xs →
      ∀ m₁ : ℕ, M₁ ≤ m₁ → Function.Surjective (resSec ι (tpow X A m₁)) := by
  obtain ⟨M₁, hM₁⟩ := ci_h1_vanishing hX n hn A hA c hc m'
  refine ⟨M₁, fun xs s' Zs _ _ ι _ hι m₁ hm => ?_⟩
  haveI : Stacks.Ample.IsInvertibleModule X (tpow X A m₁) :=
    Stacks.SheafOfModules.TensorPower.isInvertible_tensorPower _ _ _ _
  exact Stacks.AmpleSurjectiveThickening.surjective_pullbackGlobalSection_of_isZero_h1
    ι (tpow X A m₁) (hM₁ xs s' Zs ι hι m₁ hm)

end KLOS.Lsim.Dense

end
