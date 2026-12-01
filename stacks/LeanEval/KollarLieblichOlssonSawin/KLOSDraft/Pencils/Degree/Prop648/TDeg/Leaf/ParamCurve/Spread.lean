module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap

set_option maxSynthPendingDepth 3

/-!
# Domain of the rational map defined by a morphism `Spec K(X) → Y`

For `X` integral and `Y` locally of finite type over `S`, the rational map
`RationalMap.ofFunctionField sX sY φ₀` is defined at every point `x` for which `φ₀` extends to a
morphism `Spec 𝒪_{X,x} → Y` over `S`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Pencil.ParamCurve

variable {X Y S : Scheme.{u}}

theorem opens_fromSpecStalkOfMem_specializes [IrreducibleSpace X] (U : X.Opens) {x : X}
    (hx : x ∈ U) (hη : genericPoint X ∈ U) :
    Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      U.fromSpecStalkOfMem x hx = U.fromSpecStalkOfMem (genericPoint X) hη := by
  rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

theorem fromSpecStalkOfMem_specializes [IrreducibleSpace X] (f : X.PartialMap Y) {x : X}
    (hx : x ∈ f.domain) :
    Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      f.fromSpecStalkOfMem hx = f.fromFunctionField := by
  unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
  rw [← Category.assoc]
  congr 1
  rw [← cancel_mono f.domain.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

/-- The rational map `ofFunctionField sX sY φ₀` is defined at `x` as soon as `φ₀` extends to
`Spec 𝒪_{X,x} → Y` over `S`. -/
theorem mem_domain_ofFunctionField {S : Scheme.{u}} [IsIntegral X] (sX : X ⟶ S) (sY : Y ⟶ S)
    [LocallyOfFiniteType sY] (φ₀ : Spec X.functionField ⟶ Y)
    (h₀ : φ₀ ≫ sY = X.fromSpecStalk _ ≫ sX) {x : X}
    (ψ : Spec (X.presheaf.stalk x) ⟶ Y) (hψ : ψ ≫ sY = X.fromSpecStalk x ≫ sX)
    (hψ₀ : Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ ψ = φ₀) :
    x ∈ (Scheme.RationalMap.ofFunctionField sX sY φ₀ h₀).domain := by
  set p := Scheme.PartialMap.ofFromSpecStalk sX sY ψ hψ with hp
  set q := Scheme.PartialMap.ofFromSpecStalk sX sY φ₀ h₀ with hq
  have hxp : x ∈ p.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY ψ hψ
  have hηq : genericPoint X ∈ q.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY φ₀ h₀
  have hηp : genericPoint X ∈ p.domain := (genericPoint_specializes x).mem_open p.domain.2 hxp
  have hequiv : p.equiv q := by
    refine Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq (x := genericPoint X) p q hηp hηq ?_
    have h1 := fromSpecStalkOfMem_specializes p hxp
    have h2 := Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk sX sY ψ hψ
    have h3 := Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk sX sY φ₀ h₀
    calc p.fromSpecStalkOfMem hηp
        = Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
            p.fromSpecStalkOfMem hxp := h1.symm
      _ = Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ ψ := by rw [h2]
      _ = φ₀ := hψ₀
      _ = q.fromSpecStalkOfMem hηq := h3.symm
  have : p.toRationalMap = q.toRationalMap := Scheme.PartialMap.toRationalMap_eq_iff.mpr hequiv
  show x ∈ q.toRationalMap.domain
  rw [← this]
  exact p.le_domain_toRationalMap hxp

theorem toPartialMap_domain [IsReduced X] [Y.IsSeparated] (r : X ⤏ Y) :
    r.toPartialMap.domain = r.domain := by
  with_unfolding_all rfl

/-- A rational map `ofFunctionField sX sY φ₀` is a morphism on any open subscheme `U` of its
domain of definition, over `S`, and restricts to `φ₀` at the generic point. -/
theorem exists_morphism_of_le_domain [IsIntegral X] [Y.IsSeparated] [S.IsSeparated]
    (sX : X ⟶ S) (sY : Y ⟶ S) [LocallyOfFiniteType sY] (φ₀ : Spec X.functionField ⟶ Y)
    (h₀ : φ₀ ≫ sY = X.fromSpecStalk _ ≫ sX) (U : X.Opens)
    (hU : U ≤ (Scheme.RationalMap.ofFunctionField sX sY φ₀ h₀).domain) :
    ∃ g : U.toScheme ⟶ Y, g ≫ sY = U.ι ≫ sX ∧
      ∀ hη : genericPoint X ∈ U, U.fromSpecStalkOfMem (genericPoint X) hη ≫ g = φ₀ := by
  set r := Scheme.RationalMap.ofFunctionField sX sY φ₀ h₀ with hr
  letI : X.Over S := ⟨sX⟩
  letI : Y.Over S := ⟨sY⟩
  have hrover : r.IsOver S := by
    refine (Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated (S := S)).mpr ?_
    rw [Scheme.PartialMap.isOver_iff]
    simp only [Scheme.PartialMap.compHom_hom]
    exact Scheme.PartialMap.ofFromSpecStalk_comp sX sY φ₀ h₀
  have hover : r.toPartialMap.IsOver S := inferInstance
  have hover' := Scheme.PartialMap.isOver_iff.mp hover
  simp only [Scheme.PartialMap.compHom_hom] at hover'
  have hU' : U ≤ r.toPartialMap.domain := hU.trans (toPartialMap_domain r).ge
  refine ⟨X.homOfLE hU' ≫ r.toPartialMap.hom, ?_, ?_⟩
  · rw [Category.assoc]
    have := hover'
    change r.toPartialMap.hom ≫ sY = r.toPartialMap.domain.ι ≫ sX at this
    rw [this, ← Category.assoc, Scheme.homOfLE_ι]
  · intro hη
    have h1 : U.fromSpecStalkOfMem (genericPoint X) hη ≫ X.homOfLE hU' =
        r.toPartialMap.domain.fromSpecStalkOfMem (genericPoint X) (hU' hη) := by
      rw [← cancel_mono r.toPartialMap.domain.ι, Category.assoc, Scheme.homOfLE_ι,
        Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.Opens.fromSpecStalkOfMem_ι]
    rw [← Category.assoc, h1]
    have h2 : r.fromFunctionField = φ₀ :=
      Scheme.RationalMap.fromFunctionField_ofFunctionField sX sY φ₀ h₀
    rw [← h2]
    conv_rhs => rw [← Scheme.RationalMap.toRationalMap_toPartialMap r]
    rfl

end KLOS.Pencil.ParamCurve

end
