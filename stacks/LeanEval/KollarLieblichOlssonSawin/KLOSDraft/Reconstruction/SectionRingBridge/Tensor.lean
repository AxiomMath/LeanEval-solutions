module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODMulBy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODIso
public import StacksFrontier.AlgebraicGeometry.SectionTensorFormula.Scheme
public import StacksFrontier.AlgebraicGeometry.SectionProduct.MulSecFormula
public import StacksFrontier.AlgebraicGeometry.SectionProduct.MulSecFormulaLeft
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorChainSections

set_option maxSynthPendingDepth 3

/-!
# Bridge, part 1: the multiplication isomorphism `𝒪(E) ⊗ 𝒪(E') ≅ 𝒪(E + E')` for the monoidal tensor

`KLOS.OD_tensor` produces the isomorphism for Stacks' `sheafTensor`; the section-ring comparison
(KLOS `SectionRingFG.lean`) needs it for the *monoidal* tensor `⊗` of `X.Modules` (the one used by
`Stacks.TensorPowers.natTensorPow`), with the formula on pure tensors of sections, and its
compatibility with multiplication by rational functions.

Skeleton for parallel work; see `blueprint` notes in `SectionRingFG.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite TopologicalSpace

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

/-- Multiplication by a rational function `h` with `E ≤ div h + E'` (or `h = 0`). -/
theorem odCond_mul_of_le {E E' : Div X} {h : X.functionField}
    (hh : h = 0 ∨ ∀ Z : CodimOne X, E Z ≤ X.ord h Z.1 + E' Z) (U : X.Opens) (g : X.functionField)
    (hg : ODCond E U g) : ODCond E' U (h * g) := by
  rcases hh with rfl | hh
  · exact Or.inl (zero_mul g)
  rcases hg with rfl | ⟨hU, hg⟩
  · exact Or.inl (mul_zero h)
  by_cases hh0 : h = 0
  · exact Or.inl (by rw [hh0, zero_mul])
  by_cases hg0 : g = 0
  · exact Or.inl (by rw [hg0, mul_zero])
  refine Or.inr ⟨hU, fun Z hZ => ?_⟩
  have := hh Z
  have := hg Z hZ
  rw [Scheme.ord_mul hh0 hg0]
  omega

/-- `odMulBy` for a rational function with `h = 0 ∨ E ≤ div h + E'`. -/
def odMulByD (h : X.functionField) (E E' : Div X)
    (hh : h = 0 ∨ ∀ Z : CodimOne X, E Z ≤ X.ord h Z.1 + E' Z) : OD E ⟶ OD E' :=
  odMulBy h E E' (odCond_mul_of_le hh)

open PresheafOfModules in
/-- The comparison morphism for Stacks' `sheafTensor`: the sheafification-extension of the
multiplication bilinear map. -/
def odTensorHom (E E' : Div X) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
          ((Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X))⟩).obj
        (OD E)).obj (OD E') ⟶ OD (E + E') :=
  (sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm (ofBilinear (odMulBilinear E E'))

theorem odTensorHom_isIso {E E' : Div X} (hE : E.IsLocPrincipal) (hE' : E'.IsLocPrincipal) :
    IsIso (odTensorHom E E') := by
  let θ := PresheafOfModules.ofBilinear (odMulBilinear E E')
  have hloc := locallyBijective_of_local
    ((PresheafOfModules.toPresheaf _).map θ) (fun x => by
      obtain ⟨U₁, hx₁, g, hg0, hg⟩ := hE x
      obtain ⟨U₂, hx₂, g', hg0', hg'⟩ := hE' x
      refine ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, fun V hV => ?_⟩
      exact odTensor_bijective (U := U₁ ⊓ U₂) ⟨x, hx₁, hx₂⟩
        (fun Z hZ => hg Z hZ.1) (fun Z hZ => hg' Z hZ.2) hg0 hg0' hV)
  exact isIso_sheafificationHomEquiv_symm (X := X) _ (OD (E + E')) θ (hinj := hloc.1)
    (hsurj := hloc.2)

/-- The formula for `odTensorHom` on the sheafification-unit image of a pure tensor. -/
theorem odTensorHom_toSheafify (E E' : Div X) (U : X.Opens) (a : odGroup E U) (b : odGroup E' U) :
    ((odTensorHom E E').val.app (op U)
      ((Stacks.SheafOfModules.TensorSheafification.toSheafify X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) ((OD E).val ⊗ (OD E').val)).app
          (op U) (a ⊗ₜ[Γ(X, U)] b)) : odGroup (E + E') U) = odMul E E' U a b := by
  have h := PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def (𝟙 X.ringCatSheaf.obj)
    (odTensorHom E E')
  have e : PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj) (odTensorHom E E') =
      PresheafOfModules.ofBilinear (odMulBilinear E E') := Equiv.apply_symm_apply _ _
  rw [e] at h
  have h2 := congrArg (fun t => t.app (op U)) h
  have h3 := ConcreteCategory.congr_hom h2 (a ⊗ₜ[Γ(X, U)] b)
  exact h3.symm.trans (PresheafOfModules.ofBilinear_tmul (odMulBilinear E E') (op U) a b)

/-- The multiplication isomorphism `𝒪(E) ⊗ 𝒪(E') ≅ 𝒪(E + E')` for the monoidal tensor product. -/
def odTensorIso {E E' : Div X} (hE : E.IsLocPrincipal) (hE' : E'.IsLocPrincipal) :
    OD E ⊗ OD E' ≅ OD (E + E') :=
  (Stacks.SectionTensorFormula.tensorSheafIsoTensorObj X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) (OD E) (OD E')).symm ≪≫
    @asIso _ _ _ _ (odTensorHom E E') (odTensorHom_isIso hE hE')

/-- The isomorphism sends the pure tensor of two sections to their product. -/
theorem odTensorIso_tensorSection {E E' : Div X} (hE : E.IsLocPrincipal)
    (hE' : E'.IsLocPrincipal) (U : X.Opens) (a : Γ(OD E, U)) (b : Γ(OD E', U)) :
    (odTensorIso hE hE').hom.app U (Stacks.SectionTensorFormula.tensorSection (OD E) (OD E') a b)
      = (odMul E E' U a b : Γ(OD (E + E'), U)) := by
  rw [Stacks.SectionTensorFormula.tensorSection_eq]
  have := Stacks.SheafOfModules.inv_val_app_hom_val_app
    (Stacks.SectionTensorFormula.tensorSheafIsoTensorObj X.presheaf
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) (OD E) (OD E')) (op U)
    ((Stacks.SheafOfModules.TensorSheafification.toSheafify X.presheaf
        (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) ((OD E).val ⊗ (OD E').val)).app
          (op U) (a ⊗ₜ[Γ(X, U)] b))
  refine Eq.trans ?_ (odTensorHom_toSheafify E E' U a b)
  refine Eq.trans ?_ (congrArg (fun y => (odTensorHom E E').val.app (op U) y) this)
  rfl

open Stacks.SheafOfModules in
/-- Morphisms out of the monoidal tensor product agree if they agree on pure tensors of sections. -/
theorem tensor_hom_ext' {A B Q : X.Modules} {f g : A ⊗ B ⟶ Q}
    (h : ∀ (U : X.Opens) (a : Γ(A, U)) (b : Γ(B, U)),
      f.app U (Stacks.SectionTensorFormula.tensorSection A B a b) =
        g.app U (Stacks.SectionTensorFormula.tensorSection A B a b)) : f = g := by
  let e := Stacks.SectionTensorFormula.tensorSheafIsoTensorObj X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) A B
  refine (cancel_epi e.hom).1 ?_
  refine Stacks.SheafOfModules.tensorSheaf_hom_ext (A := X.presheaf) (fun U a b => ?_)
  refine (Stacks.SheafOfModules.comp_val_app_apply e.hom f U _).trans
    (Eq.trans ?_ (Stacks.SheafOfModules.comp_val_app_apply e.hom g U _).symm)
  have t1 := congrArg (fun y => Scheme.Modules.Hom.app f U.unop y)
    (Stacks.SectionTensorFormula.tensorSection_eq A B (U := U.unop) a b)
  have t2 := congrArg (fun y => Scheme.Modules.Hom.app g U.unop y)
    (Stacks.SectionTensorFormula.tensorSection_eq A B (U := U.unop) a b)
  exact t1.symm.trans ((h U.unop a b).trans t2)

/-- `odTensorIso` is compatible with multiplication by a rational function in the first factor. -/
theorem odTensorIso_odMulByD {E₁ E₂ E' : Div X} (hE₁ : E₁.IsLocPrincipal) (hE₂ : E₂.IsLocPrincipal)
    (hE' : E'.IsLocPrincipal) (h : X.functionField)
    (hh : h = 0 ∨ ∀ Z : CodimOne X, E₁ Z ≤ X.ord h Z.1 + E₂ Z)
    (hh' : h = 0 ∨ ∀ Z : CodimOne X, (E₁ + E') Z ≤ X.ord h Z.1 + (E₂ + E') Z) :
    (odMulByD h E₁ E₂ hh ▷ OD E') ≫ (odTensorIso hE₂ hE').hom =
      (odTensorIso hE₁ hE').hom ≫ odMulByD h (E₁ + E') (E₂ + E') hh' :=
  by
  refine tensor_hom_ext' (fun U a b => ?_)
  have h1 : ((odMulByD h E₁ E₂ hh ▷ OD E') ≫ (odTensorIso hE₂ hE').hom).app U
      (Stacks.SectionTensorFormula.tensorSection (OD E₁) (OD E') a b) =
      (odTensorIso hE₂ hE').hom.app U (Stacks.SectionTensorFormula.tensorSection (OD E₂) (OD E')
        ((odMulByD h E₁ E₂ hh).app U a) b) := by
    refine Eq.trans ?_ (congrArg (fun y => (odTensorIso hE₂ hE').hom.app U y)
      (Stacks.SectionTensorFormula.tensorSection_whiskerRight (odMulByD h E₁ E₂ hh) a b))
    rfl
  rw [h1]
  have h2 : ((odMulByD h E₁ E₂ hh).app U a : Γ(OD E₂, U)) =
      (⟨h * (a : odGroup E₁ U).1, odCond_mul_of_le hh U _ (a : odGroup E₁ U).2⟩ : odGroup E₂ U) :=
    Subtype.ext (odMulBy_val_app h E₁ E₂ (odCond_mul_of_le hh) U a)
  rw [h2]
  refine (odTensorIso_tensorSection hE₂ hE' U _ b).trans ?_
  have k1 := odTensorIso_tensorSection hE₁ hE' U a b
  refine Eq.trans ?_ (congrArg (fun y => (odMulByD h (E₁ + E') (E₂ + E') hh').app U y) k1).symm
  refine Subtype.ext ?_
  have := odMulBy_val_app h (E₁ + E') (E₂ + E') (odCond_mul_of_le hh') U (odMul E₁ E' U a b)
  refine Eq.trans ?_ this.symm
  change (h * (a : odGroup E₁ U).1) * (b : odGroup E' U).1 = h * ((a : odGroup E₁ U).1 * (b : odGroup E' U).1)
  ring

end KLOS

end
