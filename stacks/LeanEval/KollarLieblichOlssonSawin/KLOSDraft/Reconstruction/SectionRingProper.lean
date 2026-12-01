module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingGlue

set_option maxSynthPendingDepth 3

/-!
# `X ⟶ Proj R(D)` is closed (KLOS EF-15)

`X` is proper over a field, hence `X ⟶ Spec Γ(X, 𝒪_X)` is universally closed; `Γ(X, 𝒪_X)` is
the degree-zero part `R(D)_0` of the section ring (the constants), so the glued morphism
`j : X ⟶ Proj R(D)` composed with the separated `Proj R(D) ⟶ Spec R(D)_0` is universally closed,
hence `j` is universally closed.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {D : Div X}

instance nonempty_top_opens_projiso : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩

/-- Evaluation `T ↦ 1` on the degree-zero part of the section ring. -/
def secEval0 : ↥(secGrade (secFamily κ D) 0) →+* X.functionField :=
  secEval.comp (SetLike.GradeZero.subring (secGrade (secFamily κ D))).subtype

theorem secEval0_coe (a : ↥(secGrade (secFamily κ D) 0)) : secEval0 a = secEval (a : SectionRing κ D) :=
  rfl

theorem range_secEval0_eq (hκ : IsConstantField X κ) :
    (secEval0 (κ := κ) (D := D)).range = (X.germToFunctionField ⊤).hom.range := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    have hmem : secEval0 a ∈ L κ ((0 : ℕ) • D) := secEval_mem a.2
    by_cases h0 : secEval0 a = 0
    · exact ⟨0, by simp [h0]⟩
    obtain ⟨s, hs⟩ := exists_section_of_ord_nonneg (⊤ : X.Opens) (secEval0 a) (fun z _ hz => by
      have := eff_of_mem_L (κ := κ) hκ h0 hmem ⟨z, hz⟩
      simpa [divisorOf] using this)
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    set g := X.germToFunctionField ⊤ s with hg
    have hmem : g ∈ L κ ((0 : ℕ) • D) := by
      rw [mem_L κ hκ]
      by_cases h0 : g = 0
      · exact Or.inl h0
      right
      intro z
      have : 0 ≤ X.ord g z.1 := by
        have hz : z.1 ∈ (⊤ : X.Opens) := trivial
        refine (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord z.2 h0).1 ⟨X.presheaf.germ ⊤ z.1 hz s, ?_⟩
        rw [Scheme.algebraMap_germ_eq_germToFunctionField X hz]
      simpa [divisorOf] using this
    exact ⟨⟨secMonomial (V := secFamily κ D) 0 g hmem, secMonomial_mem _ _ _⟩,
      secEval_secMonomial (V := secFamily κ D) 0 g hmem⟩

theorem secEval0_injective : Function.Injective (secEval0 (κ := κ) (D := D)) := by
  intro a b h
  exact Subtype.ext (secEval_injOn (m := 0) a.2 b.2 h)

/-- `R(D)_0 ≃ Γ(X, 𝒪_X)`. -/
def globEquiv (hκ : IsConstantField X κ) : ↥(secGrade (secFamily κ D) 0) ≃+* Γ(X, ⊤) :=
  (Chart.ringEquivRange (secEval0 (κ := κ) (D := D)) secEval0_injective).trans
    ((RingEquiv.subringCongr (range_secEval0_eq hκ)).trans
      (Chart.ringEquivRange (X.germToFunctionField ⊤).hom
        (X.germToFunctionField_injective ⊤)).symm)

theorem germ_globEquiv (hκ : IsConstantField X κ) (a : ↥(secGrade (secFamily κ D) 0)) :
    X.germToFunctionField ⊤ (globEquiv hκ a) = secEval0 a := by
  have h := congrArg Subtype.val ((Chart.ringEquivRange (X.germToFunctionField ⊤).hom
    (X.germToFunctionField_injective ⊤)).apply_symm_apply
    ((RingEquiv.subringCongr (range_secEval0_eq hκ))
      (Chart.ringEquivRange (secEval0 (κ := κ) (D := D)) secEval0_injective a)))
  exact h

theorem awayEval_algebraMap (c : Chart κ D) (a : ↥(secGrade (secFamily κ D) 0)) :
    awayEval (V := secFamily κ D) c.g_mem c.hg0
      (algebraMap ↥(secGrade (secFamily κ D) 0)
        (HomogeneousLocalization.Away (secGrade (secFamily κ D)) c.elt) a) = secEval0 a := by
  have h1 : algebraMap (HomogeneousLocalization.Away (secGrade (secFamily κ D)) c.elt)
      (Localization.Away c.elt)
      (algebraMap ↥(secGrade (secFamily κ D) 0)
        (HomogeneousLocalization.Away (secGrade (secFamily κ D)) c.elt) a) =
      algebraMap (SectionRing κ D) (Localization.Away c.elt) (a : SectionRing κ D) := by
    show (HomogeneousLocalization.fromZeroRingHom _ _ a).val = _
    rfl
  unfold awayEval
  rw [RingHom.comp_apply, h1]
  simp only [IsLocalization.Away.lift]
  rw [IsLocalization.lift_eq]
  rfl

variable [CompactSpace X]

theorem glueHom_toSpecZero (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) :
    glueHom hκ hD ≫ Proj.toSpecZero (secGrade (secFamily κ D)) =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (globEquiv hκ).toRingHom) := by
  refine (chartCover hκ hD).hom_ext _ _ fun (c : Chart κ D) => ?_
  show c.U.ι ≫ glueHom hκ hD ≫ Proj.toSpecZero (secGrade (secFamily κ D)) =
    c.U.ι ≫ X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (globEquiv hκ).toRingHom)
  rw [← Category.assoc, ι_glueHom, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc]
  unfold Chart.toProj
  rw [Category.assoc, Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, ← Spec.map_comp]
  have key : CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom
        (secGrade (secFamily κ D)) (Submonoid.powers c.elt)) ≫
        CommRingCat.ofHom (c.ringEquiv hκ).toRingHom =
      CommRingCat.ofHom (globEquiv hκ).toRingHom ≫ X.presheaf.map (homOfLE (le_top : c.U ≤ ⊤)).op := by
    ext a
    apply X.germToFunctionField_injective c.U
    show X.germToFunctionField c.U (c.ringEquiv hκ (HomogeneousLocalization.fromZeroRingHom
        (secGrade (secFamily κ D)) (Submonoid.powers c.elt) a)) =
      X.germToFunctionField c.U (X.presheaf.map (homOfLE (le_top : c.U ≤ ⊤)).op (globEquiv hκ a))
    rw [Chart.germ_ringEquiv, X.presheaf.germ_res_apply (homOfLE (le_top : c.U ≤ ⊤))
      (genericPoint X) _ (globEquiv hκ a)]
    exact (awayEval_algebraMap c a).trans (germ_globEquiv hκ a).symm
  rw [key]

theorem universallyClosed_glueHom (hκ : IsConstantField X κ) (hD : IsBasisAmple X D) {K : Type u}
    [Field K] (f : X ⟶ Spec (.of K)) [IsProper f] : UniversallyClosed (glueHom hκ hD) := by
  have h1 : UniversallyClosed X.toSpecΓ := by
    have : UniversallyClosed (X.toSpecΓ ≫ Spec.map f.appTop) := by
      rw [← Scheme.toSpecΓ_naturality]
      infer_instance
    exact .of_comp_of_isSeparated _ (Spec.map f.appTop)
  have h2 : UniversallyClosed (glueHom hκ hD ≫ Proj.toSpecZero (secGrade (secFamily κ D))) := by
    rw [glueHom_toSpecZero]
    haveI : IsIso (Spec.map (CommRingCat.ofHom (globEquiv (D := D) hκ).toRingHom)) :=
      (inferInstance : IsIso (Spec.map (globEquiv (D := D) hκ).toCommRingCatIso.hom))
    infer_instance
  exact .of_comp_of_isSeparated _ (Proj.toSpecZero (secGrade (secFamily κ D)))

end KLOS

end
