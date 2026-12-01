module

public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.UnitTuple
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
public import StacksFrontier.AlgebraicGeometry.Curves.ProjectiveLineCriterion.BasePointFree

set_option maxSynthPendingDepth 3

/-!
# Points of `ℙⁿ` given by a generating tuple whose sections are multiples of the first one

If `s₀,…,sₙ` generate an invertible `M` on `U` and `a : T ⟶ U` is such that
`a^* sᵢ = cᵢ • a^* s₀` with `c₀ = 1`, then `a ≫ φ_{(M,s)} = homOfCoords c`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ProjectiveSpaceModuli
  Stacks.ProjectiveFromSections

universe u

namespace KLOS.Ji.GC

variable {U T : Scheme.{u}} {n : ℕ} {M : U.Modules} [Stacks.Ample.IsInvertibleModule U M]

theorem comp_toProjectiveSpaceAtUniverse_eq_homOfCoords (s : Fin (n + 1) → Γ(M, ⊤))
    (hs : GeneratesStalks s) (a : T ⟶ U) (c : Fin (n + 1) → Γ(T, ⊤)) (hc0 : c 0 = 1)
    (hc : ∀ i, pullbackGlobalSections a M (s i) =
      c i • pullbackGlobalSections a M (s 0)) :
    a ≫ toProjectiveSpaceAtUniverse s hs =
      homOfCoords c ((Ideal.eq_top_iff_one _).2 (hc0 ▸ Ideal.subset_span (Set.mem_range_self 0))) := by
  have hspan : Ideal.span (Set.range c) = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (hc0 ▸ Ideal.subset_span (Set.mem_range_self 0))
  have h1 : pointsEquiv U n (toProjectiveSpaceAtUniverse s hs) = ⟦GeneratingTuple.mk' M s hs⟧ := by
    rw [← pointsEquiv_symm_mk' s hs, Equiv.apply_symm_apply]
  have h2 : pointsEquiv T n (a ≫ toProjectiveSpaceAtUniverse s hs) =
      ⟦pullbackTuple a (GeneratingTuple.mk' M s hs)⟧ := by
    have := pointsOfHom_comp a (toProjectiveSpaceAtUniverse s hs)
    change pointsEquiv T n _ = pullbackPoints a (pointsEquiv U n _) at this
    rw [this, h1]; rfl
  rw [homOfCoords, Equiv.eq_symm_apply, h2]
  refine Quotient.sound ?_
  set M' := (Scheme.Modules.pullback a).obj M
  haveI : Stacks.Ample.IsInvertibleModule T M' :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback a M
  set s' : Fin (n + 1) → Γ(M', ⊤) := fun i => pullbackGlobalSections a M (s i) with hs'
  have hnv : ∀ y : T, y ∈ Stacks.NonvanishingOpen.nonvanishingOpen T M' (s' 0) := by
    intro y
    obtain ⟨i, hi⟩ := exists_mem_nvCover_of_generatesStalks _
      (pullbackTuple a (GeneratingTuple.mk' M s hs)).generates y
    have hi' : y ∈ nvOpen M' (c i • s' 0) := by
      have : (pullbackTuple a (GeneratingTuple.mk' M s hs)).coord i = c i • s' 0 := hc i
      rw [← this]; exact hi
    exact AlgebraicGeometry.ProjectiveLineCriterion.nvOpen_smul_le M' (c i) (s' 0) hi'
  have hφ := Stacks.ProjectiveSpaceModuli.isIso_unitHomEquiv_symm_sectionsOfTop M' (s' 0) hnv
  set φ := M'.unitHomEquiv.symm (Stacks.Divisors.sectionsOfTop M' (s' 0))
  refine ⟨(@asIso _ _ _ _ φ hφ).symm, fun i => ?_⟩
  have hφi : Scheme.Modules.Hom.app φ ⊤ (show Γ(Stacks.Ample.unitModule T, ⊤) from c i) = s' i := by
    refine (Scheme.Modules.unitHomEquiv_symm_app_apply M' _ ⊤ (c i)).trans ?_
    rw [Stacks.Divisors.sectionsOfTop_eval_top]
    have hid : M'.presheaf.map (homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤)).op = 𝟙 _ := by
      rw [show (homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤)).op = 𝟙 (Opposite.op ⊤) from rfl,
        M'.presheaf.map_id]
    rw [hid]
    exact (hc i).symm
  have h1 : φ ≫ (@asIso _ _ _ _ φ hφ).inv = 𝟙 _ := (@asIso _ _ _ _ φ hφ).hom_inv_id
  show Scheme.Modules.Hom.app (@asIso _ _ _ _ φ hφ).inv ⊤ (s' i) = c i
  rw [← hφi]
  exact congr($(congrArg (fun ψ => Scheme.Modules.Hom.app ψ ⊤) h1)
    (show Γ(Stacks.Ample.unitModule T, ⊤) from c i))

/-- The module isomorphism `f^* g^* L ≅ (f ≫ g)^* L` is injective on global sections and carries
`f^* (g^* s)` to `(f ≫ g)^* s`. -/
theorem pullbackComp_app_pullbackGlobalSections {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : Z.Modules) (s : Γ(L, ⊤)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp f g).hom.app L) ⊤
      (pullbackGlobalSections f ((Scheme.Modules.pullback g).obj L) (pullbackGlobalSections g L s)) =
      pullbackGlobalSections (f ≫ g) L s := by
  rw [← AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp]

theorem injective_app_of_isIso {X : Scheme.{u}} {F G : X.Modules} (e : F ⟶ G) [IsIso e] :
    Function.Injective (Scheme.Modules.Hom.app e ⊤) := by
  intro x y h
  have h1 : (Scheme.Modules.Hom.app e ⊤ ≫ Scheme.Modules.Hom.app (inv e) ⊤) x =
      (Scheme.Modules.Hom.app e ⊤ ≫ Scheme.Modules.Hom.app (inv e) ⊤) y := by
    simp only [ConcreteCategory.comp_apply, h]
  have h2 : Scheme.Modules.Hom.app e ⊤ ≫ Scheme.Modules.Hom.app (inv e) ⊤ = 𝟙 _ :=
    congrArg (fun ψ => Scheme.Modules.Hom.app ψ ⊤) (IsIso.hom_inv_id e)
  rwa [h2] at h1

/-- Relations between pulled-back sections can be read after identifying
`f^* g^* L` with `(f ≫ g)^* L`. -/
theorem pullbackGlobalSections_comp_rel_iff {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : Z.Modules) (s s₀ : Γ(L, ⊤)) (c : Γ(X, ⊤)) :
    pullbackGlobalSections (f ≫ g) L s = c • pullbackGlobalSections (f ≫ g) L s₀ ↔
      pullbackGlobalSections f ((Scheme.Modules.pullback g).obj L) (pullbackGlobalSections g L s) =
        c • pullbackGlobalSections f ((Scheme.Modules.pullback g).obj L)
          (pullbackGlobalSections g L s₀) := by
  have hinj := injective_app_of_isIso ((Scheme.Modules.pullbackComp f g).hom.app L)
  rw [← hinj.eq_iff, Scheme.Modules.Hom.app_smul, pullbackComp_app_pullbackGlobalSections,
    pullbackComp_app_pullbackGlobalSections]

/-- A morphism from a nonempty scheme to the spectrum of a field is an epimorphism. -/
theorem epi_of_nonempty_toSpecField {K : Type u} [Field K] {T : Scheme.{u}} [Nonempty T]
    (b : T ⟶ Spec (.of K)) : Epi b := by
  refine ⟨fun {Y} g₁ g₂ h => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty T›
  letI : Field (T.residueField x) := inferInstance
  set ψ : CommRingCat.of K ⟶ T.residueField x := Spec.preimage (T.fromSpecResidueField x ≫ b)
    with hψ
  have hψ' : Spec.map ψ = T.fromSpecResidueField x ≫ b := Spec.map_preimage _
  have hinj : Function.Injective ψ.hom := ψ.hom.injective
  haveI : Mono ψ := ConcreteCategory.mono_of_injective _ hinj
  have h2 : Spec.map ψ ≫ g₁ = Spec.map ψ ≫ g₂ := by
    rw [hψ', Category.assoc, Category.assoc, h]
  obtain ⟨⟨y₁, φ₁⟩, rfl⟩ := (Scheme.SpecToEquivOfField K Y).symm.surjective g₁
  obtain ⟨⟨y₂, φ₂⟩, rfl⟩ := (Scheme.SpecToEquivOfField K Y).symm.surjective g₂
  simp only [Scheme.SpecToEquivOfField_symm_apply] at h2 ⊢
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp] at h2
  have h3 := congrArg (Scheme.SpecToEquivOfField (T.residueField x) Y) (show
    (Scheme.SpecToEquivOfField (T.residueField x) Y).symm ⟨y₁, φ₁ ≫ ψ⟩ =
      (Scheme.SpecToEquivOfField (T.residueField x) Y).symm ⟨y₂, φ₂ ≫ ψ⟩ from h2)
  simp only [Equiv.apply_symm_apply] at h3
  obtain ⟨(rfl : y₁ = y₂), he⟩ := Scheme.SpecToEquivOfField_eq_iff.1 h3
  have : φ₁ = φ₂ := by
    rw [← cancel_mono ψ]
    simpa using he
  subst this
  rfl

end KLOS.Ji.GC

end
