module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.Defs
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes

set_option maxSynthPendingDepth 3

/-!
# N3: the function field comparison `K(V) → K(X)` and `K(C) → K(X)`

For a birational `χ : V ⟶ X` and a dominant `π : V ⟶ C` of integral schemes we construct ring maps
`eK : K(V) → K(X)` (inverse of the generic stalk map), `θC : K(C) → K(X)` and the embeddings of
all local rings into `K(X)`, with the compatibilities needed to compare `F ∩ 𝒪_{X,x}` with local
rings of `C` and `V`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N3

variable {V X C : Scheme.{u}} [IsIntegral V] [IsIntegral X] [IsIntegral C]

theorem isIso_stalkMap_generic {χ : V ⟶ X} (hχ : IsBirational χ) :
    IsIso (χ.stalkMap (genericPoint V)) :=
  hχ.isIso_stalkMap _ (by simp [genericPoints_eq_singleton])

/-- `K(V) → K(X)`, inverse of the generic stalk map of a birational morphism. -/
def eK {χ : V ⟶ X} (hχ : IsBirational χ) : V.functionField ⟶ X.functionField :=
  haveI := isIso_stalkMap_generic hχ
  inv (χ.stalkMap (genericPoint V)) ≫
    X.presheaf.stalkSpecializes (genericPoint_specializes (χ (genericPoint V)))

/-- The embedding `𝒪_{V,w} → K(X)`. -/
def iotaV {χ : V ⟶ X} (hχ : IsBirational χ) (w : V) : V.presheaf.stalk w →+* X.functionField :=
  (eK hχ).hom.comp (algebraMap (V.presheaf.stalk w) V.functionField)

theorem iotaV_injective {χ : V ⟶ X} (hχ : IsBirational χ) (w : V) :
    Function.Injective (iotaV hχ w) :=
  (RingHom.injective (eK hχ).hom).comp (IsFractionRing.injective _ _)

/-- (F1) compatibility of `χ^*` with the embeddings into `K(X)`. -/
theorem iotaV_stalkMap {χ : V ⟶ X} (hχ : IsBirational χ) (w : V)
    (a : X.presheaf.stalk (χ w)) :
    iotaV hχ w (χ.stalkMap w a) = algebraMap (X.presheaf.stalk (χ w)) X.functionField a := by
  haveI := isIso_stalkMap_generic hχ
  have h := Scheme.Hom.stalkSpecializes_stalkMap_apply χ (genericPoint V) w
    (genericPoint_specializes w) a
  change (eK hχ).hom (V.presheaf.stalkSpecializes (genericPoint_specializes w)
    (χ.stalkMap w a)) = _
  rw [← h]
  have key : ∀ y, (eK hχ).hom (χ.stalkMap (genericPoint V) y) =
      X.presheaf.stalkSpecializes (genericPoint_specializes (χ (genericPoint V))) y := by
    intro y
    simp [eK]
  rw [key]
  rw [TopCat.Presheaf.stalkSpecializes_comp_apply]
  rfl

theorem map_genericPoint (π : V ⟶ C) [IsDominant π] : π (genericPoint V) = genericPoint C :=
  ((tfae_isDominant_of_isIntegral π).out 1 2).mp (inferInstance : IsDominant π)

/-- `K(C) → K(X)`: the pull-back of rational functions along `π` followed by `eK`. -/
def thetaC {χ : V ⟶ X} (hχ : IsBirational χ) (π : V ⟶ C) [IsDominant π] :
    C.functionField ⟶ X.functionField :=
  C.presheaf.stalkSpecializes (specializes_of_eq (map_genericPoint π)) ≫
    π.stalkMap (genericPoint V) ≫ eK hχ

/-- The embedding `𝒪_{C,c} → K(X)`. -/
def iotaC {χ : V ⟶ X} (hχ : IsBirational χ) (π : V ⟶ C) [IsDominant π] (c : C) :
    C.presheaf.stalk c →+* X.functionField :=
  (thetaC hχ π).hom.comp (algebraMap (C.presheaf.stalk c) C.functionField)

theorem iotaC_apply {χ : V ⟶ X} (hχ : IsBirational χ) (π : V ⟶ C) [IsDominant π] (c : C)
    (h : π (genericPoint V) ⤳ c) (r : C.presheaf.stalk c) :
    iotaC hχ π c r =
      (eK hχ).hom (π.stalkMap (genericPoint V) (C.presheaf.stalkSpecializes h r)) := by
  change (eK hχ).hom (π.stalkMap (genericPoint V) (C.presheaf.stalkSpecializes
      (specializes_of_eq (map_genericPoint π)) (C.presheaf.stalkSpecializes
        (genericPoint_specializes c) r))) = _
  rw [TopCat.Presheaf.stalkSpecializes_comp_apply]

theorem iotaC_injective {χ : V ⟶ X} (hχ : IsBirational χ) (π : V ⟶ C) [IsDominant π] (c : C) :
    Function.Injective (iotaC hχ π c) :=
  (RingHom.injective (thetaC hχ π).hom).comp (IsFractionRing.injective _ _)

/-- (F2) compatibility of `π^*` with the embeddings into `K(X)`. -/
theorem iotaV_stalkMap_pi {χ : V ⟶ X} (hχ : IsBirational χ) (π : V ⟶ C) [IsDominant π] (w : V)
    (r : C.presheaf.stalk (π w)) :
    iotaV hχ w (π.stalkMap w r) = iotaC hχ π (π w) r := by
  have h := Scheme.Hom.stalkSpecializes_stalkMap_apply π (genericPoint V) w
    (genericPoint_specializes w) r
  change (eK hχ).hom (V.presheaf.stalkSpecializes (genericPoint_specializes w)
    (π.stalkMap w r)) = (eK hχ).hom (π.stalkMap (genericPoint V) (C.presheaf.stalkSpecializes
      (specializes_of_eq (map_genericPoint π)) (C.presheaf.stalkSpecializes
        (genericPoint_specializes (π w)) r)))
  rw [← h]
  rw [TopCat.Presheaf.stalkSpecializes_comp_apply]

theorem eK_stalkMap_generic {χ : V ⟶ X} (hχ : IsBirational χ) (y : X.presheaf.stalk (χ (genericPoint V))) :
    (eK hχ).hom (χ.stalkMap (genericPoint V) y) =
      X.presheaf.stalkSpecializes (genericPoint_specializes (χ (genericPoint V))) y := by
  haveI := isIso_stalkMap_generic hχ
  simp [eK]

theorem eK_germ {χ : V ⟶ X} (hχ : IsBirational χ) (u : Γ(X, ⊤)) :
    (eK hχ).hom (V.presheaf.germ ⊤ (genericPoint V) trivial (χ.appTop u)) =
      X.presheaf.germ ⊤ (genericPoint X) trivial u := by
  have h := Scheme.Hom.germ_stalkMap_apply χ ⊤ (genericPoint V) trivial u
  have h' : V.presheaf.germ ⊤ (genericPoint V) trivial (χ.appTop u) =
      χ.stalkMap (genericPoint V) (X.presheaf.germ ⊤ (χ (genericPoint V)) trivial u) := h.symm
  rw [h', eK_stalkMap_generic]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _

theorem thetaC_germ {χ : V ⟶ X} (hχ : IsBirational χ) (π : V ⟶ C) [IsDominant π]
    (t : Γ(C, ⊤)) :
    (thetaC hχ π).hom (C.presheaf.germ ⊤ (genericPoint C) trivial t) =
      (eK hχ).hom (V.presheaf.germ ⊤ (genericPoint V) trivial (π.appTop t)) := by
  have h := Scheme.Hom.germ_stalkMap_apply π ⊤ (genericPoint V) trivial t
  change (eK hχ).hom (π.stalkMap (genericPoint V) (C.presheaf.stalkSpecializes
    (specializes_of_eq (map_genericPoint π)) (C.presheaf.germ ⊤ (genericPoint C) trivial t))) = _
  have h2 := TopCat.Presheaf.germ_stalkSpecializes_apply C.presheaf (U := ⊤)
    (y := genericPoint C) trivial (specializes_of_eq (map_genericPoint π)) t
  rw [h2, h]
  rfl

/-- `θC` is a `k`-algebra map for the `k`-structures given by `gC` and `f`. -/
theorem thetaC_algebraMap {k : Type u} [Field k] {χ : V ⟶ X} (hχ : IsBirational χ)
    (π : V ⟶ C) [IsDominant π] (f : X ⟶ Spec (.of k)) (gC : C ⟶ Spec (.of k))
    (hcomm : π ≫ gC = χ ≫ f) (c : k) :
    (thetaC hχ π).hom (@algebraMap k C.functionField _ _ (KLOS.functionFieldAlgebra gC) c) =
      @algebraMap k X.functionField _ _ (KLOS.functionFieldAlgebra f) c := by
  change (thetaC hχ π).hom (C.presheaf.germ ⊤ (genericPoint C) trivial
    (gC.appTop ((Scheme.ΓSpecIso (.of k)).inv.hom c))) =
    X.presheaf.germ ⊤ (genericPoint X) trivial (f.appTop ((Scheme.ΓSpecIso (.of k)).inv.hom c))
  rw [thetaC_germ, ← eK_germ hχ]
  congr 2
  have := congrArg (fun g => Scheme.Hom.appTop g) hcomm
  simp only [Scheme.Hom.comp_appTop] at this
  exact congr($(CommRingCat.hom_ext_iff.mp this) ((Scheme.ΓSpecIso (.of k)).inv.hom c))

end KLOS.Chow.N3

end
