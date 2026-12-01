module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P1

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, leaf P1′: sections over a quasi-compact open of a stage

The open-subscheme version of `GlueB4P1`: the limit argument over the diagram of preimages
`opensDiagram` (Mathlib `isLimitOpensCone`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.Glue

section P1open

variable {k₁ : Type u} [Field k₁]

/-- **P1′ (uniqueness).**  Two sections over a quasi-compact open `U` of a stage agreeing over `K`
agree at a larger stage. -/
theorem exists_stage_section_open_eq_P1 (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁))
    [CompactSpace X₀] [QuasiSeparatedSpace X₀] (K : Type u) [Field K] [Algebra k₁ K]
    (k₂ : IntermediateField k₁ K) (hk₂ : k₂.FG) (U : (bc X₀ f₀ k₂).Opens)
    (hU : IsCompact (U : Set (bc X₀ f₀ k₂))) (s t : Γ(bc X₀ f₀ k₂, U))
    (h : (bcTower X₀ f₀ k₂ K).app U s = (bcTower X₀ f₀ k₂ K).app U t) :
    ∃ (k₃ : IntermediateField k₁ K) (hk : k₂ ≤ k₃) (_ : k₃.FG),
      (bcMap X₀ f₀ (IntermediateField.inclusion hk)).app U s =
        (bcMap X₀ f₀ (IntermediateField.inclusion hk)).app U t := by
  haveI := fun {L M : (FGIF k₁ K)ᵒᵖ} (g : L ⟶ M) => stageDiag_map_isAffineHom K X₀ f₀ g
  obtain ⟨j, f, hf⟩ := exists_app_map_eq_map_of_isLimit (stageDiag K X₀ f₀) _
    (stageConeIsLimit K X₀ f₀) (i := Opposite.op ⟨k₂, hk₂⟩) (U := U) hU s t h
  exact ⟨j.unop.1, leOfHom f.unop, j.unop.2, hf⟩

theorem app_eq_map_eqToHom_of_eq_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) {V : Y.Opens}
    {W : X.Opens} (e : W ≤ f ⁻¹ᵁ V) (hW : f ⁻¹ᵁ V = W) (a : Γ(Y, V)) (s : Γ(X, W))
    (h : s = f.appLE V W e a) :
    f.app V a = X.presheaf.map (eqToHom hW).op s := by
  subst h
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp]
  have : (homOfLE e).op ≫ (eqToHom hW).op = 𝟙 _ := Subsingleton.elim _ _
  rw [this, CategoryTheory.Functor.map_id]
  rfl

/-- **P1′ (existence).** -/
theorem exists_stage_section_open_P1 (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (CommRingCat.of k₁))
    [CompactSpace X₀] [QuasiSeparatedSpace X₀] (K : Type u) [Field K] [Algebra k₁ K]
    (k₂ : IntermediateField k₁ K) (hk₂ : k₂.FG) (U : (bc X₀ f₀ k₂).Opens)
    (hU : IsCompact (U : Set (bc X₀ f₀ k₂))) (s : Γ(bc X₀ f₀ K, bcTower X₀ f₀ k₂ K ⁻¹ᵁ U)) :
    ∃ (k₃ : IntermediateField k₁ K) (hk : k₂ ≤ k₃) (_ : k₃.FG)
      (s₀ : Γ(bc X₀ f₀ k₃, bcMap X₀ f₀ (IntermediateField.inclusion hk) ⁻¹ᵁ U))
      (hW : bcTower X₀ f₀ k₃ K ⁻¹ᵁ (bcMap X₀ f₀ (IntermediateField.inclusion hk) ⁻¹ᵁ U) =
        bcTower X₀ f₀ k₂ K ⁻¹ᵁ U),
      (bcTower X₀ f₀ k₃ K).app _ s₀ = (bc X₀ f₀ K).presheaf.map (eqToHom hW).op s := by
  haveI := fun {L M : (FGIF k₁ K)ᵒᵖ} (g : L ⟶ M) => stageDiag_map_isAffineHom K X₀ f₀ g
  haveI := stageDiag_compactSpace K X₀ f₀
  haveI := stageDiag_quasiSeparatedSpace K X₀ f₀
  set i : (FGIF k₁ K)ᵒᵖ := Opposite.op ⟨k₂, hk₂⟩ with hi
  obtain ⟨U, rfl⟩ : ∃ U' : ((stageDiag K X₀ f₀).obj i).Opens, U' = U := ⟨U, rfl⟩
  obtain ⟨s, rfl⟩ : ∃ s' : Γ((stageCone K X₀ f₀).pt, (stageCone K X₀ f₀).π.app i ⁻¹ᵁ U),
      s' = s := ⟨s, rfl⟩
  have hc := stageConeIsLimit K X₀ f₀
  have hO := isLimitOpensCone (stageDiag K X₀ f₀) (stageCone K X₀ f₀) hc i U
  haveI : ∀ j : Over i, CompactSpace ((opensDiagram (stageDiag K X₀ f₀) i U).obj j) := by
    intro j
    have ha := stageDiag_map_isAffineHom K X₀ f₀ j.hom
    have hj : IsCompact (X := (stageDiag K X₀ f₀).obj j.left)
        ((stageDiag K X₀ f₀).map j.hom ⁻¹ᵁ U : Set _) :=
      Scheme.Hom.isCompact_preimage _ hU
    exact isCompact_iff_compactSpace.mp hj
  haveI : ∀ j : Over i, QuasiSeparatedSpace ((opensDiagram (stageDiag K X₀ f₀) i U).obj j) := by
    intro j
    have := stageDiag_quasiSeparatedSpace K X₀ f₀ j.left
    have h1 : Mono (((stageDiag K X₀ f₀).map j.hom ⁻¹ᵁ U).ι) := inferInstance
    have h2 : IsSeparated (((stageDiag K X₀ f₀).map j.hom ⁻¹ᵁ U).ι) := inferInstance
    have h3 : QuasiSeparated (((stageDiag K X₀ f₀).map j.hom ⁻¹ᵁ U).ι) := inferInstance
    have h4 : QuasiSeparatedSpace ↥((stageDiag K X₀ f₀).map j.hom ⁻¹ᵁ U) :=
      quasiSeparatedSpace_of_quasiSeparated (((stageDiag K X₀ f₀).map j.hom ⁻¹ᵁ U).ι)
    exact h4
  haveI : ∀ {a b : Over i} (g : a ⟶ b),
      IsAffineHom ((opensDiagram (stageDiag K X₀ f₀) i U).map g) := fun g => inferInstance
  obtain ⟨j, t, ht⟩ := exists_appTop_π_eq_of_isLimit (opensDiagram (stageDiag K X₀ f₀) i U) _ hO
    (ConcreteCategory.hom (((stageCone K X₀ f₀).π.app i ⁻¹ᵁ U).topIso.inv) s)
  have hW : (stageCone K X₀ f₀).π.app j.left ⁻¹ᵁ ((stageDiag K X₀ f₀).map j.hom ⁻¹ᵁ U) =
      (stageCone K X₀ f₀).π.app i ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, (stageCone K X₀ f₀).w j.hom]
  refine ⟨j.left.unop.1, leOfHom j.hom.unop, j.left.unop.2,
    ConcreteCategory.hom (((stageDiag K X₀ f₀).map j.hom ⁻¹ᵁ U).topIso.hom) t, hW, ?_⟩
  set V := (stageDiag K X₀ f₀).map j.hom ⁻¹ᵁ U with hV
  have e : (stageCone K X₀ f₀).π.app i ⁻¹ᵁ U ≤ (stageCone K X₀ f₀).π.app j.left ⁻¹ᵁ V :=
    hW.symm.le
  have h1 : ConcreteCategory.hom
      (Scheme.Hom.appTop ((opensCone (stageDiag K X₀ f₀) (stageCone K X₀ f₀) i U).π.app j)) t =
      ConcreteCategory.hom ((stageCone K X₀ f₀).π.app i ⁻¹ᵁ U).topIso.inv
        (ConcreteCategory.hom (Scheme.Hom.appLE ((stageCone K X₀ f₀).π.app j.left) V
          ((stageCone K X₀ f₀).π.app i ⁻¹ᵁ U) e) (ConcreteCategory.hom V.topIso.hom t)) := by
    change ConcreteCategory.hom (Scheme.Hom.app (Scheme.Hom.resLE _ _ _ _) ⊤) t = _
    rw [Scheme.Hom.resLE_app_top]
    rfl
  have h2 : s = ConcreteCategory.hom (Scheme.Hom.appLE ((stageCone K X₀ f₀).π.app j.left) V
      ((stageCone K X₀ f₀).π.app i ⁻¹ᵁ U) e) (ConcreteCategory.hom V.topIso.hom t) := by
    have := congrArg (ConcreteCategory.hom ((stageCone K X₀ f₀).π.app i ⁻¹ᵁ U).topIso.hom)
      (ht.trans h1)
    rwa [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at this
  exact app_eq_map_eqToHom_of_eq_appLE _ e hW _ _ h2

end P1open

end KLOS.Descent.Glue

end
