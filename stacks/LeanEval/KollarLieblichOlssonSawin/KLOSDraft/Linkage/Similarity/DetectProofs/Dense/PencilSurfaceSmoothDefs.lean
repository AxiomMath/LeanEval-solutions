module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Serre.Generic

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf B2 of `surface_pencil_uniform`: definitions for the smoothness leaves

For a pencil `(σ, τ)` of sections of an invertible sheaf `L` on `S ⟶ Spec K`, `smMemι` is the
closed immersion of the member `Z(σ + uτ)`, `SmAt` is pointwise smoothness of the member over `K`
at a point `z` of the member, `IsBasePt` says that the image of `z` lies in the base locus.
`GenQ P` says that `P σ τ` holds for all `σ` and all `τ` in a generic set (the shape of the
leaves, `P` ranging over the properties of the pencil).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

section Pencil

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  (gS : S ⟶ Spec (.of K)) (L : S.Modules)
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] (σ τ : Γ(L, ⊤))

/-- The closed immersion of the member `Z(σ + uτ)` of the pencil. -/
abbrev smMemι (u : K) : pencilMember L σ τ u gS ⟶ S :=
  (Stacks.Chow.zeroSchemeOfSection S L (pencilSec L σ τ u gS)).subschemeι

/-- The member `Z(σ + uτ)` is smooth over `K` at its point `z`. -/
def SmAt (u : K) (z : pencilMember L σ τ u gS) : Prop :=
  InfinitesimalLifting.SmoothAt (smMemι gS L σ τ u ≫ gS) z

/-- The point `z` of the member `Z(σ + uτ)` lies over the base locus `Z(σ) ∩ Z(τ)`. -/
def IsBasePt (u : K) (z : pencilMember L σ τ u gS) : Prop :=
  smMemι gS L σ τ u z ∈ zeroSetOf L σ ∩ zeroSetOf L τ

end Pencil

section GenQ

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- `P σ' τ'` holds for every section `σ'` and every `τ'` in a generic set. -/
def GenQ (m₁ : ℕ) (P : Γ(resMod ι A m₁, ⊤) → Γ(resMod ι A m₁, ⊤) → Prop) : Prop :=
  ∀ σ' : Γ(resMod ι A m₁, ⊤), ∃ G' : Set (∀ _ : Fin 1, Γ(resMod ι A m₁, ⊤)),
    IsGeneric (ι ≫ f) (fun _ : Fin 1 => resMod ι A m₁) G' ∧ ∀ τ' ∈ G', P σ' (τ' 0)

variable {f ι A}

theorem GenQ.and {m₁ : ℕ} {P Q : Γ(resMod ι A m₁, ⊤) → Γ(resMod ι A m₁, ⊤) → Prop}
    (hP : GenQ f ι A m₁ P) (hQ : GenQ f ι A m₁ Q) :
    GenQ f ι A m₁ (fun σ τ => P σ τ ∧ Q σ τ) := fun σ' => by
  obtain ⟨G₁, h₁, p₁⟩ := hP σ'
  obtain ⟨G₂, h₂, p₂⟩ := hQ σ'
  exact ⟨G₁ ∩ G₂, h₁.inter h₂, fun τ' ht => ⟨p₁ τ' ht.1, p₂ τ' ht.2⟩⟩

theorem GenQ.mono {m₁ : ℕ} {P Q : Γ(resMod ι A m₁, ⊤) → Γ(resMod ι A m₁, ⊤) → Prop}
    (hP : GenQ f ι A m₁ P) (h : ∀ σ τ, P σ τ → Q σ τ) : GenQ f ι A m₁ Q := fun σ' => by
  obtain ⟨G₁, h₁, p₁⟩ := hP σ'
  exact ⟨G₁, h₁, fun τ' ht => h _ _ (p₁ τ' ht)⟩

end GenQ

section Map

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] (A : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] {c : ℕ} {xs : Finset (CodimOne X)}

/-- `SurfUniform` is monotone in the property. -/
theorem SurfUniform.map
    {Q₁ Q₂ : ∀ (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
      [IsClosedImmersion ι] (m₁ : ℕ), Prop}
    (h : SurfUniform (c := c) f A xs Q₁)
    (himp : ∀ (Zs : Scheme.{u}) [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X)
      [IsClosedImmersion ι] (m₁ : ℕ), Q₁ Zs ι m₁ → Q₂ Zs ι m₁) :
    SurfUniform (c := c) f A xs Q₂ := by
  obtain ⟨a₁, ha₁, N, h⟩ := h
  refine ⟨a₁, ha₁, N, fun m' hm' => ?_⟩
  obtain ⟨M₂, U, hU, hQ⟩ := h m' hm'
  exact ⟨M₂, U, hU, fun s' hs' Zs _ _ ι _ hw m₁ hm ha =>
    himp Zs ι m₁ (hQ s' hs' Zs ι hw m₁ hm ha)⟩

end Map

end KLOS.Lsim.Dense

end
