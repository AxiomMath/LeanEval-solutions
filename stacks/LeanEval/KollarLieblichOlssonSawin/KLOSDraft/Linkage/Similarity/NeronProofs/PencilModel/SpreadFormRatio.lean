module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV
import StacksFrontier.AlgebraicGeometry.Modules.InvertibleStalkFree
import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Trivialize

set_option maxSynthPendingDepth 3

/-!
# Division of one section by another on its nonvanishing open
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]

/-- **Division by a section on its nonvanishing open**: `t₀ = c t₁` on `U = X_{t₁}` for a function
`c ∈ Γ(S, U)`, and at every point `x ∈ U` and stalk basis `e` with `t₀ = a e`, `t₁ = b e`, the germ
of `c` satisfies `c_x b = a`. -/
theorem exists_ratio_fn (t₀ t₁ : Γ(L, ⊤)) :
    ∃ c : Γ(S, Stacks.NonvanishingOpen.nonvanishingOpen S L t₁),
      ∀ (x : S) (hx : x ∈ Stacks.NonvanishingOpen.nonvanishingOpen S L t₁)
        (e : L.presheaf.stalk x), IsStalkBasis L x e → ∀ a b : S.presheaf.stalk x,
        (L.presheaf.Γgerm x).hom t₀ = a • e → (L.presheaf.Γgerm x).hom t₁ = b • e →
        (S.presheaf.germ _ x hx).hom c * b = a := by
  obtain ⟨c, hc⟩ := (Stacks.NonvanishingSpelling.bijective_smul S L t₁
    (le_refl (Stacks.NonvanishingOpen.nonvanishingOpen S L t₁))).2
    (L.presheaf.map (homOfLE (le_top : Stacks.NonvanishingOpen.nonvanishingOpen S L t₁ ≤ ⊤)).op t₀)
  refine ⟨c, fun x hx e he a b h0 h1 => ?_⟩
  have h2 := congrArg (L.presheaf.germ _ x hx).hom hc
  simp only at h2
  rw [Stacks.ModuleStalk.germ_smul L x _ hx, L.presheaf.Γgerm_res_apply x hx,
    L.presheaf.Γgerm_res_apply x hx, h0, h1, smul_smul] at h2
  exact he.injective h2

end KLOS.Lsim

end
