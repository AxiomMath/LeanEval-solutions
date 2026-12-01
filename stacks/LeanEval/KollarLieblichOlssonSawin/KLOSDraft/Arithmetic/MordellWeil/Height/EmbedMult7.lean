module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedMult3

set_option maxSynthPendingDepth 3

/-!
# Scalars of the structure sheaf acting on sections (node `HT-3`, piece (b), step 7)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace Opposite

namespace KLOS.MordellWeil.Height.EmbedMult

universe u

attribute [local instance] Stacks.SheafOfModules.monoidalCategory
  Stacks.SheafOfModules.monoidalPreadditive Stacks.SheafOfModules.braidedCategory

variable {X : Scheme.{u}}

/-- The ring of global functions, as the sections of the structure sheaf of the module category. -/
abbrev Gam (X : Scheme.{u}) : Type u :=
  (Stacks.SheafOfModules.TensorSheafification.structureSheaf X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X)).obj.obj (op ⊤)

/-- The scalar (value at `1`) of an endomorphism of the unit. -/
def sc (b : 𝟙_ (MC X) ⟶ 𝟙_ (MC X)) : Gam X := EE (𝟙_ (MC X)) b

theorem app_eq_mul (a : Gam X) (b : 𝟙_ (MC X) ⟶ 𝟙_ (MC X)) :
    ConcreteCategory.hom (b.val.app (op ⊤)) a = a * sc b := by
  let u1 : (𝟙_ (MC X)).val.obj (op ⊤) := (1 : Gam X)
  have h := (b.val.app (op ⊤)).hom.map_smul a u1
  have step1 : ConcreteCategory.hom (b.val.app (op ⊤)) a =
      ConcreteCategory.hom (b.val.app (op ⊤)) (a • u1) :=
    congrArg (fun z => ConcreteCategory.hom (b.val.app (op ⊤)) z) (mul_one a).symm
  exact step1.trans h

/-- The endomorphism of the unit with scalar `a`. -/
def scal (a : Gam X) : 𝟙_ (MC X) ⟶ 𝟙_ (MC X) := (EE (𝟙_ (MC X))).symm a

theorem sc_scal (a : Gam X) : sc (scal a) = a := (EE (𝟙_ (MC X))).apply_symm_apply a

theorem scal_add (a a' : Gam X) : scal (a + a') = scal a + scal a' := map_add _ _ _

theorem scal_mul (a a' : Gam X) : scal (a * a') = scal a ≫ scal a' := by
  apply (EE (𝟙_ (MC X))).injective
  have h1 : EE (𝟙_ (MC X)) (scal (a * a')) = a * a' := (EE (𝟙_ (MC X))).apply_symm_apply _
  have h2 : EE (𝟙_ (MC X)) (scal a ≫ scal a') = a * a' := by
    rw [EE_comp]
    have : EE (𝟙_ (MC X)) (scal a) = a := (EE (𝟙_ (MC X))).apply_symm_apply _
    rw [this]
    exact (app_eq_mul a (scal a')).trans (congrArg (a * ·) (sc_scal a'))
  exact h1.trans h2.symm

theorem scal_one : scal (1 : Gam X) = 𝟙 _ := by
  apply (EE (𝟙_ (MC X))).injective
  have h1 := (EE (𝟙_ (MC X))).apply_symm_apply (1 : Gam X)
  exact h1.trans rfl

variable (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]

/-- The power system of tensor powers. -/
abbrev PS : Stacks.Monoidal.PowerSystem (MC X) :=
  Stacks.SheafOfModules.Invertible.tensorPowerSystem X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) L

theorem smul_comp_left {a b : ℕ} (c : 𝟙_ (MC X) ⟶ 𝟙_ (MC X)) (s : Sec L a) (t : Sec L b) :
    smul L (c ≫ s) t = c ≫ smul L s t := by
  show secTensor (c ≫ s) t ≫ ((PS L).mulIso a b).hom = c ≫ (secTensor s t ≫ ((PS L).mulIso a b).hom)
  rw [secTensor_eq, secTensor_eq]
  simp

theorem smul_comp_right {a b : ℕ} (c : 𝟙_ (MC X) ⟶ 𝟙_ (MC X)) (s : Sec L a) (t : Sec L b) :
    smul L s (c ≫ t) = c ≫ smul L s t := by
  show secTensor s (c ≫ t) ≫ ((PS L).mulIso a b).hom = c ≫ (secTensor s t ≫ ((PS L).mulIso a b).hom)
  rw [secTensor_eq', secTensor_eq']
  simp

/-- The unit section of degree `0`. -/
abbrev one0 : Sec L 0 := (PS L).sectionOne

/-- The scalar `a` as a section of `L^{⊗ 0}`. -/
def sc0 (a : Gam X) : Sec L 0 := scal a ≫ one0 L

/-- Multiplication by the scalar `b ≫ 1` in the graded ring is precomposition with `b`. -/
theorem of0_mul_of {a : ℕ} (b : 𝟙_ (MC X) ⟶ 𝟙_ (MC X)) (u : Sec L a) :
    DirectSum.of (fun n : ℕ => Sec L n) 0 (b ≫ one0 L) *
        DirectSum.of (fun n : ℕ => Sec L n) a u =
      DirectSum.of (fun n : ℕ => Sec L n) a (b ≫ u) := by
  have h : smul L u (b ≫ one0 L) = b ≫ u := by
    rw [smul_comp_right]
    exact congrArg (b ≫ ·) ((PS L).sectionMul_sectionOne u)
  rw [mul_comm]
  exact (of_smul L u (b ≫ one0 L)).symm.trans (congrArg _ h)

/-- The ring homomorphism `R → ⨁ₙ Γ(L^n)` attached to `φ : R →+* Γ(X, 𝒪_X)`. -/
def alphaHom {R : Type*} [CommRing R] (φ : R →+* Gam X) : R →+* GR L where
  toFun r := DirectSum.of (fun n : ℕ => Sec L n) 0 (sc0 L (φ r))
  map_one' := by
    have h : sc0 L (φ 1) = one0 L := by
      rw [map_one, sc0, scal_one, Category.id_comp]
    rw [h]
    exact (DirectSum.one_def (fun n : ℕ => Sec L n)).symm
  map_mul' r r' := by
    have h : sc0 L (φ (r * r')) = scal (φ r) ≫ sc0 L (φ r') := by
      rw [map_mul, sc0, sc0, scal_mul, Category.assoc]
    show DirectSum.of (fun n : ℕ => Sec L n) 0 (sc0 L (φ (r * r'))) = _
    rw [h]
    exact (of0_mul_of L (scal (φ r)) (sc0 L (φ r'))).symm.trans rfl
  map_zero' := by
    have h : sc0 L (φ 0) = 0 := by
      rw [map_zero, sc0]
      have : scal (0 : Gam X) = 0 := map_zero (EE (𝟙_ (MC X))).symm
      rw [this, Limits.zero_comp]
    show DirectSum.of (fun n : ℕ => Sec L n) 0 (sc0 L (φ 0)) = 0
    rw [h, map_zero]
  map_add' r r' := by
    have h : sc0 L (φ (r + r')) = sc0 L (φ r) + sc0 L (φ r') := by
      rw [map_add, sc0, sc0, sc0, scal_add, Preadditive.add_comp]
    show DirectSum.of (fun n : ℕ => Sec L n) 0 (sc0 L (φ (r + r'))) = _
    rw [h, map_add]

theorem alphaHom_mul_of {R : Type*} [CommRing R] (φ : R →+* Gam X) (r : R) {a : ℕ} (u : Sec L a) :
    alphaHom L φ r * DirectSum.of (fun n : ℕ => Sec L n) a u =
      DirectSum.of (fun n : ℕ => Sec L n) a (scal (φ r) ≫ u) :=
  of0_mul_of L (scal (φ r)) u

end KLOS.MordellWeil.Height.EmbedMult

end
