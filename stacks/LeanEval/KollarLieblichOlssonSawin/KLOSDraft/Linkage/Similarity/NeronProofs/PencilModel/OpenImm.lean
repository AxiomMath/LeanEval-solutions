module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV

set_option maxSynthPendingDepth 3

/-!
# `OpenImm`: the graph closure is an open subscheme of `S` away from `s₁ = 0`

Over the open `{s₁ ≠ 0}` of `S`, `Γ ⟶ S` is an isomorphism onto that open
(`exists_isIso_graphZ_restrict`); hence any open `Q ⊆ W` lying over `{s₁ ≠ 0}` maps to `S` by an
open immersion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

variable {S : Scheme.{u}} {L : S.Modules}
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] {s₀ s₁ : Γ(L, ⊤)}
  {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}

/-- An open `Q ⊆ W` lying over `{s₁ ≠ 0}` maps to `S` by an open immersion. -/
theorem isOpenImmersion_graphOver_of_avoid
    (Uo : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens) (Q : (graphOver L s₀ s₁ gS Uo).Opens)
    (hQ : ∀ w ∈ Q, graphOverToS L s₀ s₁ gS Uo w ∉ zeroSetOf L s₁) :
    IsOpenImmersion (Q.ι ≫ graphOverToS L s₀ s₁ gS Uo) := by
  have hU : ∀ y ∈ Stacks.NonvanishingOpen.nonvanishingOpen S L s₁, y ∉ zeroSetOf L s₁ :=
    fun y hy hy' => hy' hy
  set N := Stacks.NonvanishingOpen.nonvanishingOpen S L s₁
  obtain ⟨g', hg', hcomm⟩ := exists_isIso_graphZ_restrict (L := L) (s₀ := s₀) (s₁ := s₁) N hU
  -- `Q ⟶ Γ`
  let qΓ : Q.toScheme ⟶ graphZ L s₀ s₁ := Q.ι ≫ (graphToLine L s₀ s₁ gS ⁻¹ᵁ Uo).ι
  haveI : IsOpenImmersion qΓ := inferInstance
  let l : Q.toScheme ⟶ (graphToS L s₀ s₁ ⁻¹ᵁ N).toScheme := IsOpenImmersion.lift (graphToS L s₀ s₁ ⁻¹ᵁ N).ι qΓ (by
    rintro _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    have := hQ q.1 q.2
    exact Classical.not_not.1 this)
  have hl : l ≫ (graphToS L s₀ s₁ ⁻¹ᵁ N).ι = qΓ := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion l := by
    haveI : IsOpenImmersion (l ≫ (graphToS L s₀ s₁ ⁻¹ᵁ N).ι) := by rw [hl]; infer_instance
    exact IsOpenImmersion.of_comp l (graphToS L s₀ s₁ ⁻¹ᵁ N).ι
  have : Q.ι ≫ graphOverToS L s₀ s₁ gS Uo = (l ≫ g') ≫ N.ι := by
    rw [Category.assoc, ← hcomm, ← Category.assoc, hl]
    simp [qΓ, graphOverToS]
  rw [this]
  infer_instance

end KLOS.Lsim

end
