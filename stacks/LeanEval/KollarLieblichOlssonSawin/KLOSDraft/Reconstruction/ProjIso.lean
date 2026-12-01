module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingProj

set_option maxSynthPendingDepth 3

/-!
# A graded isomorphism of section rings gives an isomorphism of schemes (KLOS N4.2.7)

For `D` ample with section ring generated in degree one, `X ≅ Proj (⊕_m L(mD))` (EF-15; the zero
locus of a homogeneous `f ∈ L(mD)` is `supp (div f + mD)`). A multiplicative family of bijective
`σ`-semilinear maps `γ_m : L_X(mD) → L_Y(mD')` is a graded ring isomorphism, hence induces an
isomorphism `X ≅ Y` matching the supports of the divisors of corresponding sections.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y]
  [IsLocallyNoetherian Y]

section Data

variable (κX κY : Type u) [Field κX] [Algebra κX X.functionField]
    [Field κY] [Algebra κY Y.functionField] {D : Div X} {D' : Div Y}
    (σ : κX ≃+* κY) (γ : ∀ m : ℕ, L κX (m • D) →ₛₗ[(σ : κX →+* κY)] L κY (m • D'))

/-- The graded isomorphism datum of a multiplicative family of semilinear bijections. -/
def gammaData (hγ : ∀ m, Function.Bijective (γ m))
    (hmul : ∀ m n (f : L κX (m • D)) (g : L κX (n • D))
        (h : (f : X.functionField) * (g : X.functionField) ∈ L κX ((m + n) • D)),
        ((γ (m + n) ⟨_, h⟩ : L κY _) : Y.functionField) =
          (γ m f : Y.functionField) * (γ n g : Y.functionField)) :
    GradedIsoData (secFamily κX D) (secFamily κY D') where
  toFun m :=
    { toFun := fun a => ⟨(γ m ⟨a.1, a.2⟩ : Y.functionField), (γ m ⟨a.1, a.2⟩).2⟩
      map_zero' := by
        apply Subtype.ext
        show ((γ m ⟨0, _⟩ : L κY _) : Y.functionField) = 0
        have : (⟨0, _⟩ : L κX (m • D)) = 0 := rfl
        rw [this, map_zero]; rfl
      map_add' := fun a b => by
        apply Subtype.ext
        show ((γ m ⟨a.1 + b.1, _⟩ : L κY _) : Y.functionField) = _
        have : (⟨a.1 + b.1, add_mem a.2 b.2⟩ : L κX (m • D)) = ⟨a.1, a.2⟩ + ⟨b.1, b.2⟩ := rfl
        rw [this, map_add]; rfl }
  bijective m := by
    constructor
    · intro a b hab
      have h := Subtype.ext_iff.mp hab
      have h' : γ m ⟨a.1, a.2⟩ = γ m ⟨b.1, b.2⟩ := Subtype.ext h
      have := (hγ m).1 h'
      exact Subtype.ext (congrArg Subtype.val this)
    · intro b
      obtain ⟨a, ha⟩ := (hγ m).2 ⟨b.1, b.2⟩
      exact ⟨⟨a.1, a.2⟩, Subtype.ext (congrArg Subtype.val ha)⟩
  map_one := by
    have hm : (1 : X.functionField) * 1 ∈ L κX ((0 + 0 : ℕ) • D) := by
      rw [mul_one]; exact one_mem_L_zero_smul κX D
    have h1 := hmul 0 0 ⟨1, one_mem_L_zero_smul κX D⟩ ⟨1, one_mem_L_zero_smul κX D⟩ hm
    have e : (⟨1 * 1, hm⟩ : L κX ((0 + 0 : ℕ) • D)) = ⟨1, one_mem_L_zero_smul κX D⟩ :=
      Subtype.ext (mul_one _)
    rw [e] at h1
    have hne : ((γ 0 ⟨1, one_mem_L_zero_smul κX D⟩ : L κY ((0 : ℕ) • D')) : Y.functionField) ≠ 0 := by
      intro h0
      have : γ 0 ⟨1, one_mem_L_zero_smul κX D⟩ = γ 0 0 := by rw [map_zero]; exact Subtype.ext h0
      have := (hγ 0).1 this
      exact one_ne_zero (congrArg Subtype.val this)
    show ((γ 0 ⟨1, one_mem_L_zero_smul κX D⟩ : L κY ((0 : ℕ) • D')) : Y.functionField) = 1
    have h3 : ((γ 0 ⟨1, one_mem_L_zero_smul κX D⟩ : L κY ((0 : ℕ) • D')) : Y.functionField) *
        ((γ 0 ⟨1, one_mem_L_zero_smul κX D⟩ : L κY ((0 : ℕ) • D')) : Y.functionField) =
        ((γ 0 ⟨1, one_mem_L_zero_smul κX D⟩ : L κY ((0 : ℕ) • D')) : Y.functionField) * 1 := by
      rw [mul_one, ← h1]
    exact mul_left_cancel₀ hne h3
  map_mul i j a b := by
    exact hmul i j ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ (GradedFamily.mul_mem a.2 b.2)

end Data

theorem mem_preimage_iff' {A B : Scheme.{u}} (g : A ⟶ B) (U : B.Opens) (a : A) :
    a ∈ ((g ⁻¹ᵁ U : A.Opens) : Set A) ↔ g a ∈ (U : Set B) := Iff.rfl

theorem exists_iso_of_gamma (κX κY : Type u) [Field κX] [Algebra κX X.functionField]
    [Field κY] [Algebra κY Y.functionField]
    (hX : GoodVariety X κX) (hY : GoodVariety Y κY) {D : Div X} {D' : Div Y}
    (hD : IsBasisAmple X D) (hD' : IsBasisAmple Y D')
    (hgenX : GeneratedInDegreeOne κX D) (hgenY : GeneratedInDegreeOne κY D')
    (σ : κX ≃+* κY) (γ : ∀ m : ℕ, L κX (m • D) →ₛₗ[(σ : κX →+* κY)] L κY (m • D'))
    (hγ : ∀ m, Function.Bijective (γ m))
    (hmul : ∀ m n (f : L κX (m • D)) (g : L κX (n • D))
        (h : (f : X.functionField) * (g : X.functionField) ∈ L κX ((m + n) • D)),
        ((γ (m + n) ⟨_, h⟩ : L κY _) : Y.functionField) =
          (γ m f : Y.functionField) * (γ n g : Y.functionField)) :
    ∃ iso : X ≅ Y, ∀ m (f : L κX (m • D)), f ≠ 0 →
      (iso.hom : X → Y) '' (divisorOf (f : X.functionField) + m • D).supp =
        (divisorOf (γ m f : Y.functionField) + m • D').supp := by
  obtain ⟨φX, hφX⟩ := exists_iso_proj κX D hX hD
  obtain ⟨φY, hφY⟩ := exists_iso_proj κY D' hY hD'
  set d := gammaData κX κY σ γ hγ hmul with hd
  refine ⟨φX ≪≫ d.projIso ≪≫ φY.symm, fun m f hf => ?_⟩
  have hγf : γ m f ≠ 0 := fun h => hf ((hγ m).1 (h.trans (map_zero _).symm))
  -- the image of the monomial of `f` under the induced ring map is the monomial of `γ m f`
  have hmon : d.ringHom (secMonomial m (f : X.functionField) f.2) =
      secMonomial m (γ m f : Y.functionField) (γ m f).2 := by
    apply Subtype.ext
    apply Polynomial.ext
    intro n
    rw [GradedIsoData.ringHom_coeff]
    show _ = (Polynomial.monomial m (γ m f : Y.functionField)).coeff n
    rw [Polynomial.coeff_monomial]
    by_cases hnm : m = n
    · subst hnm
      rw [if_pos rfl]
      have e : (⟨(secMonomial m (f : X.functionField) f.2).1.coeff m,
          (secMonomial m (f : X.functionField) f.2).2 m⟩ : secFamily κX D m) = ⟨f.1, f.2⟩ :=
        Subtype.ext (by show (Polynomial.monomial m (f : X.functionField)).coeff m = _; simp)
      rw [e]; rfl
    · rw [if_neg hnm]
      have e : (⟨(secMonomial m (f : X.functionField) f.2).1.coeff n,
          (secMonomial m (f : X.functionField) f.2).2 n⟩ : secFamily κX D n) = 0 :=
        Subtype.ext (by
          show (Polynomial.monomial m (f : X.functionField)).coeff n = 0
          simp [Polynomial.coeff_monomial, hnm])
      rw [e, map_zero]; rfl
  have hX' := hφX m f hf
  have hY' := hφY m (γ m f) hγf
  have hP : (d.projHom ⁻¹ᵁ Proj.basicOpen (secGrade (secFamily κY D'))
      (secMonomial m (γ m f : Y.functionField) (γ m f).2)) =
      Proj.basicOpen (secGrade (secFamily κX D)) (secMonomial m (f : X.functionField) f.2) := by
    rw [← hmon]; exact d.projHom_preimage_basicOpen _
  have key : ((φX ≪≫ d.projIso ≪≫ φY.symm).hom : X → Y) ⁻¹'
      (divisorOf (γ m f : Y.functionField) + m • D').suppᶜ =
      (divisorOf (f : X.functionField) + m • D).suppᶜ := by
    rw [← hX', ← hY']
    ext x
    simp only [Set.mem_preimage]
    have e1 : φY.hom ((φX ≪≫ d.projIso ≪≫ φY.symm).hom x) = d.projHom (φX.hom x) := by
      simp [GradedIsoData.projIso]
    have hP' : ∀ z : AlgebraicGeometry.Proj (secGrade (secFamily κX D)), (d.projHom z ∈ (Proj.basicOpen
        (secGrade (secFamily κY D')) (secMonomial m (γ m f : Y.functionField) (γ m f).2) :
        Set (AlgebraicGeometry.Proj (secGrade (secFamily κY D'))))) ↔ z ∈ (Proj.basicOpen (secGrade (secFamily κX D))
        (secMonomial m (f : X.functionField) f.2) : Set _) := fun z => by
      rw [← hP]; exact (mem_preimage_iff' _ _ _).symm
    refine (mem_preimage_iff' _ _ _).trans (Iff.trans ?_ ((hP' _).trans (mem_preimage_iff' _ _ _).symm))
    rw [e1]
  have hsurj : Function.Surjective ((φX ≪≫ d.projIso ≪≫ φY.symm).hom : X → Y) :=
    by
      have := (Scheme.homeoOfIso (φX ≪≫ d.projIso ≪≫ φY.symm)).surjective
      rwa [Scheme.coe_homeoOfIso] at this
  have key' : ((φX ≪≫ d.projIso ≪≫ φY.symm).hom : X → Y) ⁻¹'
      (divisorOf (γ m f : Y.functionField) + m • D').supp =
      (divisorOf (f : X.functionField) + m • D).supp := by
    have := congrArg (fun T => Tᶜ) key
    simpa [Set.preimage_compl] using this
  rw [← key']
  exact Set.image_preimage_eq _ hsurj

end KLOS

end
