module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingBridge.Tensor
public import StacksFrontier.AlgebraicGeometry.GradedSections.Monoidal

set_option maxSynthPendingDepth 3

/-!
# Bridge, part 2: `𝒪(D)^{⊗ m} ≅ 𝒪(m D)` compatibly with the section-ring product

`odPowIso m : natTensorPow (OD D) m ≅ OD (m • D)` is built by recursion from `odTensorIso`; the key
property is that the Stacks product `t ≫ mulMap s m` of sections corresponds to the product of
rational functions (`odPowIso_mulMap`).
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

open Stacks.TensorPowers Stacks.GradedSections

/-- `𝒪(D)^{⊗ m} ≅ 𝒪(m D)`, with `odPowIso 0` the unit isomorphism. -/
def odPowIso {D : Div X} (hD : D.IsLocPrincipal) : (m : ℕ) → natTensorPow (OD D) m ≅ OD (m • D)
  | 0 => (Iso.refl _ : natTensorPow (OD D) 0 ≅ 𝟙_ X.Modules) ≪≫
      (AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (Stacks.SectionProduct.hStruct X)) ≪≫
      odUnitIso ≪≫ eqToIso (by rw [zero_smul])
  | m + 1 => (Iso.refl _ : natTensorPow (OD D) (m + 1) ≅ natTensorPow (OD D) m ⊗ OD D) ≪≫
      whiskerRightIso (odPowIso hD m) (OD D) ≪≫ odTensorIso (hD.nsmul m) hD ≪≫
      eqToIso (by rw [succ_nsmul])

/-- The rational function carried by a section of `𝒪(D)^{⊗ n}` (through `odPowIso`). -/
def odFn {D : Div X} (hD : D.IsLocPrincipal) (n : ℕ) (s : powSections (OD D) n) :
    X.functionField :=
  ((Stacks.SectionProduct.globalSection X _ (s ≫ (odPowIso hD n).hom) :
    Γ(OD (n • D), ⊤)) : odGroup (n • D) ⊤).1

theorem odFn_cond {D : Div X} (hD : D.IsLocPrincipal) (n : ℕ) (s : powSections (OD D) n) :
    odFn hD n s = 0 ∨ ∀ Z : CodimOne X, 0 ≤ X.ord (odFn hD n s) Z.1 + (n • D) Z := by
  have := (((Stacks.SectionProduct.globalSection X _ (s ≫ (odPowIso hD n).hom) :
    Γ(OD (n • D), ⊤)) : odGroup (n • D) ⊤)).2
  rcases this with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (fun Z => h Z trivial)

theorem odFn_le {D : Div X} (hD : D.IsLocPrincipal) (n m : ℕ) (s : powSections (OD D) n) :
    odFn hD n s = 0 ∨
      ∀ Z : CodimOne X, (m • D) Z ≤ X.ord (odFn hD n s) Z.1 + ((n + m) • D) Z := by
  rcases odFn_cond hD n s with h | h
  · exact Or.inl h
  · refine Or.inr fun Z => ?_
    have := h Z
    rw [add_smul]
    simp only [Pi.add_apply] at *
    omega

theorem cat_aux {C : Type*} [Category C] {P Q Q' R R' S T : C} (a : P ⟶ Q) (μ : Q ⟶ Q')
    (θ : Q' ⟶ R) (c1 : R ⟶ S) (θ' : Q ⟶ R') (c2 : R' ⟶ T) (ν : T ⟶ S) (μ' : R' ⟶ R)
    {κ' : R' ⟶ S} (key : μ ≫ θ = θ' ≫ μ') (h1 : μ' ≫ c1 = κ') (h2 : c2 ≫ ν = κ') :
    a ≫ μ ≫ θ ≫ c1 = (a ≫ θ' ≫ c2) ≫ ν := by
  rw [reassoc_of% key, h1, ← h2]; simp

theorem odMulByD_eqToHom (h : X.functionField) {E E₁ E₂ : Div X} (heq : E₁ = E₂)
    (hh : h = 0 ∨ ∀ Z : CodimOne X, E Z ≤ X.ord h Z.1 + E₁ Z)
    (hh' : h = 0 ∨ ∀ Z : CodimOne X, E Z ≤ X.ord h Z.1 + E₂ Z) :
    odMulByD h E E₁ hh ≫ eqToHom (congrArg OD heq) = odMulByD h E E₂ hh' := by
  subst heq; simp

theorem eqToHom_odMulByD (h : X.functionField) {E E₁ E₂ : Div X} (heq : E = E₁)
    (hh : h = 0 ∨ ∀ Z : CodimOne X, E₁ Z ≤ X.ord h Z.1 + E₂ Z)
    (hh' : h = 0 ∨ ∀ Z : CodimOne X, E Z ≤ X.ord h Z.1 + E₂ Z) :
    eqToHom (congrArg OD heq) ≫ odMulByD h E₁ E₂ hh = odMulByD h E E₂ hh' := by
  subst heq; simp

theorem val_eqToHom_od {E E' : Div X} (h : E = E') (U : X.Opens) (g : odGroup E U) :
    (((eqToHom (congrArg OD h) : OD E ⟶ OD E').val.app (op U)) g : odGroup E' U).1 = g.1 := by
  subst h; rfl

theorem odUnitIso_hom_val_one :
    ((odUnitIso (X := X)).hom.val.app (op (⊤ : X.Opens)) (1 : Γ(X, ⊤)) : odGroup (0 : Div X) ⊤).1 =
      1 := by
  have hU : ((⊤ : X.Opens) : Set X).Nonempty := ⟨genericPoint X, trivial⟩
  have hg : ∀ Z : CodimOne X, Z.1 ∈ (⊤ : X.Opens) → (0 : Div X) Z + X.ord (1 : X.functionField) Z.1 = 0 :=
    fun Z _ => by simp [ord_one]
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have := odTriv_val_of_nonempty (D := (0 : Div X)) (U := ⊤) hU hg (le_top : (⊤ : X.Opens) ≤ ⊤) hU 1
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · simp

/-- The value of the unit isomorphism on the global section `1`. -/
theorem odPowIso_zero_globalSection {D : Div X} (hD : D.IsLocPrincipal) :
    (((Stacks.SectionProduct.globalSection X _ (odPowIso hD 0).hom :
      Γ(OD ((0 : ℕ) • D), ⊤)) : odGroup ((0 : ℕ) • D) ⊤).1 : X.functionField) = 1 := by
  have e0 : (odPowIso hD 0).hom =
      (AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (Stacks.SectionProduct.hStruct X)).hom ≫
        odUnitIso.hom ≫ eqToHom (congrArg OD (zero_smul ℕ D).symm) := by
    simp only [odPowIso, Iso.trans_hom, Iso.refl_hom, eqToIso.hom, Category.id_comp]
    rfl
  have h1 := Stacks.SectionProduct.globalSection_eq_app_monoidalUnitSection (OD ((0 : ℕ) • D))
    (odPowIso hD 0).hom
  refine (congrArg Subtype.val h1).trans ?_
  rw [e0]
  have hu := PresheafOfModules.hom_congr_apply
    (Stacks.SectionTensorFormula.toSheafify_comp_sheafifyCounit_val X.presheaf
      (Stacks.SectionProduct.hStruct X) (SheafOfModules.unit X.ringCatSheaf))
    (op (⊤ : X.Opens)) (1 : Γ(X, ⊤))
  have hL : ((AlgebraicGeometry.SheafOfModules.unitIso X.presheaf
      (Stacks.SectionProduct.hStruct X)).hom.val.app (op (⊤ : X.Opens)))
      (Stacks.SectionProduct.monoidalUnitSection X ⊤) = (1 : Γ(X, ⊤)) := hu
  calc _ = (((eqToHom (congrArg OD (zero_smul ℕ D).symm) : OD (0 : Div X) ⟶ OD ((0 : ℕ) • D)).val.app
        (op (⊤ : X.Opens))) ((odUnitIso.hom.val.app (op (⊤ : X.Opens)))
          ((AlgebraicGeometry.SheafOfModules.unitIso X.presheaf
            (Stacks.SectionProduct.hStruct X)).hom.val.app (op (⊤ : X.Opens))
              (Stacks.SectionProduct.monoidalUnitSection X ⊤)))).1 := rfl
    _ = ((odUnitIso.hom.val.app (op (⊤ : X.Opens))) (1 : Γ(X, ⊤)) : odGroup (0 : Div X) ⊤).1 := by
      refine (val_eqToHom_od (zero_smul ℕ D).symm ⊤ _).trans ?_
      rw [hL]
    _ = 1 := odUnitIso_hom_val_one

/-- **The Stacks product corresponds to the product of functions**: the morphism `mulMap s m`
becomes multiplication by the function of `s`. -/
theorem odPowIso_mulMap {D : Div X} (hD : D.IsLocPrincipal) (n m : ℕ) (s : powSections (OD D) n) :
    mulMap s m ≫ (odPowIso hD (n + m)).hom =
      (odPowIso hD m).hom ≫ odMulByD (odFn hD n s) (m • D) ((n + m) • D) (odFn_le hD n m s) := by
  induction m with
  | zero =>
    refine (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X _).injective ?_
    change Stacks.SectionProduct.globalSection X _ (s ≫ (odPowIso hD n).hom) =
      Stacks.SectionProduct.globalSection X _ ((odPowIso hD 0).hom ≫ odMulByD (odFn hD n s) ((0 : ℕ) • D) ((n + 0) • D) (odFn_le hD n 0 s))
    refine Subtype.ext ?_
    have rhs : ((Stacks.SectionProduct.globalSection X _ ((odPowIso hD 0).hom ≫
        odMulByD (odFn hD n s) ((0 : ℕ) • D) ((n + 0) • D) (odFn_le hD n 0 s)) :
          Γ(OD ((n + 0) • D), ⊤)) : odGroup ((n + 0) • D) ⊤).1 =
        odFn hD n s * (((Stacks.SectionProduct.globalSection X _ (odPowIso hD 0).hom :
          Γ(OD ((0 : ℕ) • D), ⊤)) : odGroup ((0 : ℕ) • D) ⊤).1) := by
      exact odMulBy_val_app (odFn hD n s) ((0 : ℕ) • D) ((n + 0) • D)
        (odCond_mul_of_le (odFn_le hD n 0 s)) ⊤ _
    refine Eq.trans ?_ rhs.symm
    rw [odPowIso_zero_globalSection hD, mul_one]
    rfl
  | succ m ih =>
    have hle := odFn_le hD n m s
    have hle' : odFn hD n s = 0 ∨ ∀ Z : CodimOne X,
        (m • D + D) Z ≤ X.ord (odFn hD n s) Z.1 + ((n + m) • D + D) Z := by
      rcases hle with h | h
      · exact Or.inl h
      · exact Or.inr fun Z => by have := h Z; simp only [Pi.add_apply] at *; omega
    have key := odTensorIso_odMulByD (hD.nsmul m) (hD.nsmul (n + m)) hD (odFn hD n s) hle hle'
    have e1 : (odPowIso hD (n + m + 1)).hom =
        (whiskerRightIso (odPowIso hD (n + m)) (OD D)).hom ≫
          (odTensorIso (hD.nsmul (n + m)) hD).hom ≫ eqToHom (congrArg OD (succ_nsmul D (n + m)).symm) := by
      simp only [odPowIso, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, eqToIso.hom,
        Category.id_comp, Category.assoc]
      rfl
    have e2 : (odPowIso hD (m + 1)).hom =
        (whiskerRightIso (odPowIso hD m) (OD D)).hom ≫
          (odTensorIso (hD.nsmul m) hD).hom ≫ eqToHom (congrArg OD (succ_nsmul D m).symm) := by
      simp only [odPowIso, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, eqToIso.hom,
        Category.id_comp, Category.assoc]
      rfl
    show mulMap s (m + 1) ≫ (odPowIso hD (n + m + 1)).hom = _
    rw [mulMap_succ, e1, e2]
    have c1 : (n + m) • D + D = (n + (m + 1)) • D := (succ_nsmul D (n + m)).symm
    have c2 : m • D + D = (m + 1) • D := (succ_nsmul D m).symm
    have hx : odFn hD n s = 0 ∨ ∀ Z : CodimOne X,
        (m • D + D) Z ≤ X.ord (odFn hD n s) Z.1 + ((n + (m + 1)) • D) Z := by
      rcases hle' with h' | h'
      · exact Or.inl h'
      · exact Or.inr fun Z => by have := h' Z; rw [c1] at this; exact this
    have hc1 := odMulByD_eqToHom (odFn hD n s) c1 hle' hx
    have hc2 := eqToHom_odMulByD (odFn hD n s) c2 (odFn_le hD n (m + 1) s) hx
    simp only [whiskerRightIso_hom, Category.assoc]
    erw [← comp_whiskerRight_assoc, ih]
    erw [comp_whiskerRight_assoc]
    exact cat_aux _ _ _ _ _ _ _ _ key hc1 hc2

/-- The function of a product of sections is the product of the functions. -/
theorem odFn_mul {D : Div X} (hD : D.IsLocPrincipal) (n m : ℕ) (s : powSections (OD D) n)
    (t : powSections (OD D) m) : odFn hD (n + m) (mul s t) = odFn hD n s * odFn hD m t := by
  have h1 : mul s t ≫ (odPowIso hD (n + m)).hom =
      (t ≫ (odPowIso hD m).hom) ≫ odMulByD (odFn hD n s) (m • D) ((n + m) • D) (odFn_le hD n m s) := by
    rw [Category.assoc, ← odPowIso_mulMap hD n m s]
    rfl
  unfold odFn
  rw [h1]
  refine (odMulBy_val_app (odFn hD n s) (m • D) ((n + m) • D)
    (odCond_mul_of_le (odFn_le hD n m s)) ⊤ _).trans ?_
  rfl

/-- `s ↦ odFn s` is additive. -/
theorem odFn_add {D : Div X} (hD : D.IsLocPrincipal) (n : ℕ) (s t : powSections (OD D) n) :
    odFn hD n (s + t) = odFn hD n s + odFn hD n t := by
  unfold odFn
  rw [Preadditive.add_comp]
  have := map_add (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X (OD (n • D)))
    (s ≫ (odPowIso hD n).hom) (t ≫ (odPowIso hD n).hom)
  exact congrArg Subtype.val this

/-- `odFn` is injective. -/
theorem odFn_injective {D : Div X} (hD : D.IsLocPrincipal) (n : ℕ) :
    Function.Injective (odFn hD n) := by
  intro s t hst
  have h1 : Stacks.SectionProduct.globalSection X _ (s ≫ (odPowIso hD n).hom) =
      Stacks.SectionProduct.globalSection X _ (t ≫ (odPowIso hD n).hom) := Subtype.ext hst
  have h2 := (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X _).injective h1
  exact (cancel_mono (odPowIso hD n).hom).1 h2

/-- The image of `odFn` in degree `n` is `L(nD)` (sections of `𝒪(nD)` over `⊤`). -/
theorem odFn_range {κ : Type u} [Field κ] [Algebra κ X.functionField] (hc : IsConstantField X κ)
    {D : Div X} (hD : D.IsLocPrincipal) (n : ℕ) :
    Set.range (odFn hD n) = (L κ (n • D) : Set X.functionField) := by
  ext f
  constructor
  · rintro ⟨s, rfl⟩
    exact (odCond_top_iff κ (n • D) hc _).1
      (((Stacks.SectionProduct.globalSection X _ (s ≫ (odPowIso hD n).hom) :
        Γ(OD (n • D), ⊤)) : odGroup (n • D) ⊤).2)
  · intro hf
    let σ : Γ(OD (n • D), ⊤) := odSectionsEquiv κ (n • D) hc ⟨f, hf⟩
    refine ⟨(Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X (OD (n • D))).symm σ ≫
      (odPowIso hD n).inv, ?_⟩
    unfold odFn
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change (((Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv X (OD (n • D))) _ :
      Γ(OD (n • D), ⊤)) : odGroup (n • D) ⊤).1 = f
    rw [AddEquiv.apply_symm_apply]
    rfl

end KLOS

end
