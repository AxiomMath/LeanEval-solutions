module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import Mathlib.AlgebraicGeometry.AffineSpace

set_option maxSynthPendingDepth 3

/-!
# The graph closure of a pencil, over the base field `K` (book 8.4.7, steps (a)–(c))

For `S` over `K`, `L` invertible and `s₀, s₁ ∈ Γ(S, L)`, the graph closure of `S ⇢ ℙ¹` is cut out in
`S × ℙ¹` by `s₀ v + s₁ w`.  Over the affine line `𝔸¹_K = {[1 : t]}` it is the zero scheme `Γ` of
`s₀ + t s₁ ∈ Γ(𝔸¹_S, pr₁^* L)`, with `𝔸¹_S = 𝔸(PUnit.{u+1}; S)`.  `Γ_u = C_u` for `u ∈ K`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K]

/-- The structure map `𝔸¹_S ⟶ S`. -/
abbrev lineToBase (S : Scheme.{u}) : 𝔸(PUnit.{u+1}; S) ⟶ S := 𝔸(PUnit.{u+1}; S) ↘ S

/-- The section `s₀ + t s₁` of `pr₁^* L` on `𝔸¹_S`. -/
def graphSec (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) :
    Γ((Scheme.Modules.pullback (lineToBase S)).obj L, ⊤) :=
  resSec (lineToBase S) L s₀ + AffineSpace.coord S PUnit.unit • resSec (lineToBase S) L s₁

/-- The (affine part of the) graph closure `Γ ⊂ 𝔸¹_S`. -/
abbrev graphZ (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) : Scheme.{u} :=
  (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)).subscheme

/-- The projection `Γ ⟶ S` (`π₁`). -/
def graphToS (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) : graphZ L s₀ s₁ ⟶ S :=
  (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)).subschemeι ≫ lineToBase S

/-- The projection `Γ ⟶ 𝔸¹_K` (the pencil parameter `t`). -/
def graphToLine (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K)) :
    graphZ L s₀ s₁ ⟶ 𝔸(PUnit.{u+1}; Spec (.of K)) :=
  (Stacks.Chow.zeroSchemeOfSection 𝔸(PUnit.{u+1}; S) _ (graphSec L s₀ s₁)).subschemeι ≫
    AffineSpace.map PUnit.{u+1} gS

/-- The part `W = Γ|_{U₀}` of the graph closure over an open `U₀ ⊂ 𝔸¹_K`. -/
abbrev graphOver (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K))
    (Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens) : Scheme.{u} :=
  (graphToLine L s₀ s₁ gS ⁻¹ᵁ Uo).toScheme

/-- The projection `W ⟶ S`. -/
def graphOverToS (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K))
    (Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens) : graphOver L s₀ s₁ gS Uo ⟶ S :=
  (graphToLine L s₀ s₁ gS ⁻¹ᵁ Uo).ι ≫ graphToS L s₀ s₁

/-- The projection `W ⟶ 𝔸¹_K`. -/
def graphOverToLine (L : S.Modules) (s₀ s₁ : Γ(L, ⊤)) (gS : S ⟶ Spec (.of K))
    (Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens) :
    graphOver L s₀ s₁ gS Uo ⟶ 𝔸(PUnit.{u+1}; Spec (.of K)) :=
  (graphToLine L s₀ s₁ gS ⁻¹ᵁ Uo).ι ≫ graphToLine L s₀ s₁ gS

end KLOS.Lsim

end
