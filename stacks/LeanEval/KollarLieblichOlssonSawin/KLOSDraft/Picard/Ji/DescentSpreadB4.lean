module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.DescentSpreadB3

set_option maxSynthPendingDepth 3

/-!
# Assembly of `exists_spread_sections`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Classical Stacks.Ample

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem exists_spread_sections_general {k₀ : Type u} [Field k₀] [Algebra k₀ k]
    {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)} [IsProper f₀]
    (f : X ⟶ Spec (.of k)) (M₀ : X₀.Modules) (M : X.Modules)
    [SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2 M₀]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (e : Bertini.baseChange f₀ k ≅ X) (he : e.hom ≫ f = Lefschetz.bcStruct f₀ k)
    (eL : (Scheme.Modules.pullback e.hom).obj M ≅ Lefschetz.bcModule f₀ k M₀) :
    ∃ (b₀ : Module.Basis (Fin (Module.finrank k₀ (Stacks.Bertini.globalSections k₀ f₀ M₀))) k₀
        (Stacks.Bertini.globalSections k₀ f₀ M₀))
      (b : Module.Basis (Fin (Module.finrank k₀ (Stacks.Bertini.globalSections k₀ f₀ M₀))) k
        (Stacks.Bertini.globalSections k f M))
      (emb : Stacks.Bertini.globalSections k₀ f₀ M₀ →ₛₗ[algebraMap k₀ k]
        Stacks.Bertini.globalSections k f M),
      (∀ i, emb (b₀ i) = b i) ∧
      ∀ s₀ : Stacks.Bertini.globalSections k₀ f₀ M₀,
        ∃ eZ : Bertini.baseChange
          ((Stacks.Divisors.zeroScheme X₀ M₀ s₀).subschemeι ≫ f₀) k ≅
          (Stacks.Divisors.zeroScheme X M (emb s₀)).subscheme,
        eZ.hom ≫ (Stacks.Divisors.zeroScheme X M (emb s₀)).subschemeι =
          Lefschetz.bcMap (f := f₀) k (Stacks.Divisors.zeroScheme X₀ M₀ s₀).subschemeι ≫
            e.hom := by
  haveI : FiniteDimensional k₀ (Stacks.Bertini.globalSections k₀ f₀ M₀) :=
    finiteDimensional_globalSections f₀ M₀
  haveI : CompactSpace X₀ := ⟨by simpa using (quasiCompact_iff_forall_isAffineOpen.1 (inferInstance : QuasiCompact f₀) ⊤
      (isAffineOpen_top _))⟩
  haveI : M₀.IsQuasicoherent := Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule M₀
  set T := LinearEquiv.ofBijective (transportₗ f₀ M₀ f M e he eL)
    (bijective_transportₗ f₀ M₀ f M e he eL)
  obtain ⟨bk, hbk⟩ := exists_bcBasis (k := k) f₀ M₀
    (Module.finBasis k₀ (Stacks.Bertini.globalSections k₀ f₀ M₀))
  refine ⟨Module.finBasis k₀ (Stacks.Bertini.globalSections k₀ f₀ M₀), bk.map T.symm,
    T.symm.toLinearMap ∘ₛₗ bcSecₗ f₀ M₀, fun i => ?_, fun s₀ => ?_⟩
  · simp [hbk, bcSecₗ]
    rfl
  · refine exists_zeroScheme_iso f₀ e M₀ M eL s₀ _ ?_
    have h := T.apply_symm_apply (bcSecₗ f₀ M₀ s₀)
    exact h

theorem exists_spread_sections_proof {f : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]
    (L₀ : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L₀] {d : ℕ}
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPowModule X L₀ (d : ℤ))]
    (V : Submodule k (Stacks.Bertini.globalSections k f (tensorPowModule X L₀ (d : ℤ))))
    (hV : V = ⊤)
    {k₀ : Type u} [Field k₀] [Algebra k₀ k] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)}
    [IsIntegral X₀] [IsLocallyNoetherian X₀] [IsProper f₀]
    {L₀' : X₀.Modules} [SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2 L₀']
    [SheafOfModules.IsInvertible X₀.presheaf X₀.ringCatSheaf.2 (tensorPowModule X₀ L₀' (d : ℤ))]
    (e : Bertini.baseChange f₀ k ≅ X) (he : e.hom ≫ f = Lefschetz.bcStruct f₀ k)
    (eL : (Scheme.Modules.pullback e.hom).obj (tensorPowModule X L₀ (d : ℤ)) ≅
        Lefschetz.bcModule f₀ k (tensorPowModule X₀ L₀' (d : ℤ))) :
    ∃ (V₀ : Submodule k₀ (Stacks.Bertini.globalSections k₀ f₀ (tensorPowModule X₀ L₀' (d : ℤ))))
      (_ : V₀ = ⊤)
      (n : ℕ) (b₀ : Module.Basis (Fin n) k₀ V₀) (b : Module.Basis (Fin n) k V)
      (emb : V₀ →ₛₗ[algebraMap k₀ k] V), (∀ i, emb (b₀ i) = b i) ∧
      ∀ s₀ : V₀, ∃ eZ : Bertini.baseChange
          ((Stacks.Divisors.zeroScheme X₀ (tensorPowModule X₀ L₀' (d : ℤ)) s₀.1).subschemeι ≫ f₀) k ≅
          (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ)) (emb s₀).1).subscheme,
        eZ.hom ≫ (Stacks.Divisors.zeroScheme X (tensorPowModule X L₀ (d : ℤ)) (emb s₀).1).subschemeι =
          Lefschetz.bcMap (f := f₀) k (Stacks.Divisors.zeroScheme X₀ (tensorPowModule X₀ L₀' (d : ℤ)) s₀.1).subschemeι ≫
            e.hom := by
  subst hV
  obtain ⟨b₀, b, emb, hemb, hZ⟩ := exists_spread_sections_general (k₀ := k₀) f
    (tensorPowModule X₀ L₀' (d : ℤ)) (tensorPowModule X L₀ (d : ℤ)) e he eL
  refine ⟨⊤, rfl, _, b₀.map Submodule.topEquiv.symm, b.map Submodule.topEquiv.symm,
    Submodule.topEquiv.symm.toLinearMap ∘ₛₗ emb ∘ₛₗ Submodule.topEquiv.toLinearMap, ?_, ?_⟩
  · intro i
    simp [hemb]
  · intro s₀
    exact hZ s₀.1

end KLOS.Ji

end
