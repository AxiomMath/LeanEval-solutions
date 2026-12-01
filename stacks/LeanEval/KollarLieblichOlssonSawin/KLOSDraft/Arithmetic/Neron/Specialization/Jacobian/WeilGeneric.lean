module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.WeilCore
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Integral

set_option maxSynthPendingDepth 3

/-!
# Weil's theorem: the canonical generic point of an abelian variety
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)
open CartesianMonoidalCategory

universe u

namespace KLOS.Neron.Spec

section Schemes

theorem genericPoint_map_of_isDominant {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] (f : X ⟶ Y) [IsDominant f] : f (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  have := (genericPoint_spec X).image f.continuous
  convert this using 1
  rw [Set.image_univ, f.denseRange.closure_range]

/-- A morphism `Spec M ⟶ X` from a field with image `z` factors through `Spec κ(z)`. -/
theorem exists_factor_residueField {X : Scheme.{u}} (M : Type u) [Field M]
    (h : Spec (CommRingCat.of M) ⟶ X) (z : X)
    (hz : h (IsLocalRing.closedPoint ↑(CommRingCat.of M)) = z) :
    ∃ ρ : X.residueField z ⟶ CommRingCat.of M, h = Spec.map ρ ≫ X.fromSpecResidueField z := by
  have h1 := (Scheme.SpecToEquivOfField M X).symm_apply_apply h
  generalize hxg : Scheme.SpecToEquivOfField M X h = p at h1
  obtain ⟨x, g⟩ := p
  have hx : x = h (IsLocalRing.closedPoint ↑(CommRingCat.of M)) := by
    have := congrArg Sigma.fst hxg
    rw [Scheme.SpecToEquivOfField_apply_fst] at this
    exact this.symm
  have hh : h = Spec.map g ≫ X.fromSpecResidueField x := by
    rw [← h1, Scheme.SpecToEquivOfField_symm_apply]
  have hxz : x = z := hx.trans hz
  subst hxz
  exact ⟨g, hh⟩

end Schemes

section Canonical

variable {K : Type u} [Field K] (J : Over (Spec (CommRingCat.of K))) [GrpObj J]
  [IsAbelianVariety K J]

/-- The function field of an abelian variety, as the residue field of the generic point. -/
abbrev gptField : Type u := J.left.residueField (genericPoint J.left)

/-- The structure map `K → K(J)`. -/
def gptφ : K →+* gptField J :=
  (Spec.preimage (J.left.fromSpecResidueField (genericPoint J.left) ≫ J.hom)).hom

theorem gpt_spec :
    Spec.map (CommRingCat.ofHom (gptφ J)) =
      J.left.fromSpecResidueField (genericPoint J.left) ≫ J.hom := by
  have := Spec.map_preimage (J.left.fromSpecResidueField (genericPoint J.left) ≫ J.hom)
  exact this

/-- The generic point of `J` as a `K(J)`-valued point. -/
def gptξ : PtsAt J (gptφ J) :=
  Over.homMk (J.left.fromSpecResidueField (genericPoint J.left)) (by
    simpa using (gpt_spec J).symm)

end Canonical

section Schemes2

/-- A surjective morphism of integral schemes induces a map of function fields compatible with
the generic points. -/
theorem exists_function_field_map {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (p : Y ⟶ X)
    [Surjective p] :
    ∃ ρ : X.residueField (genericPoint X) ⟶ Y.residueField (genericPoint Y),
      Y.fromSpecResidueField (genericPoint Y) ≫ p =
        Spec.map ρ ≫ X.fromSpecResidueField (genericPoint X) := by
  haveI : IsDominant p := inferInstance
  have hp := genericPoint_map_of_isDominant p
  exact exists_factor_residueField (Y.residueField (genericPoint Y))
    (Y.fromSpecResidueField (genericPoint Y) ≫ p) (genericPoint X) (by
      have h1 : (Y.fromSpecResidueField (genericPoint Y))
          (IsLocalRing.closedPoint (Y.residueField (genericPoint Y))) = genericPoint Y :=
        Scheme.fromSpecResidueField_apply _ _
      exact (congrArg p h1).trans hp)

end Schemes2

theorem ringHom_eq_of_spec_eq {A B : Type u} [CommRing A] [CommRing B] {a b : A →+* B}
    (h : Spec.map (CommRingCat.ofHom a) = Spec.map (CommRingCat.ofHom b)) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

section Spread

variable {K : Type u} [Field K] {J : Over (Spec (CommRingCat.of K))} [GrpObj J]
  {L : Type u} [Field L] (φ : K →+* L)

/-- `Spec L` as a `K`-scheme. -/
abbrev XL : Over (Spec (CommRingCat.of K)) := Over.mk (Spec.map (CommRingCat.ofHom φ))

/-- Translation by `x ∈ J(L)` on `J_L = J ⊗ XL`. -/
def translateL (x : XL φ ⟶ J) : J ⊗ XL φ ⟶ J ⊗ XL φ :=
  lift ((snd J (XL φ) ≫ x) * fst J (XL φ)) (snd J (XL φ))

def translateL' (x : XL φ ⟶ J) : J ⊗ XL φ ⟶ J ⊗ XL φ :=
  lift ((snd J (XL φ) ≫ x)⁻¹ * fst J (XL φ)) (snd J (XL φ))

theorem translateL_comp (x : XL φ ⟶ J) : translateL φ x ≫ translateL' φ x = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [translateL, translateL', MonObj.comp_mul, GrpObj.comp_inv]
  · simp [translateL, translateL']

theorem translateL'_comp (x : XL φ ⟶ J) : translateL' φ x ≫ translateL φ x = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [translateL, translateL', MonObj.comp_mul, GrpObj.comp_inv]
  · simp [translateL, translateL']

instance (x : XL φ ⟶ J) : IsIso (translateL φ x) :=
  ⟨translateL' φ x, translateL_comp φ x, translateL'_comp φ x⟩

theorem translateL_fst (x : XL φ ⟶ J) :
    translateL φ x ≫ fst J (XL φ) = snd J (XL φ) ≫ x * fst J (XL φ) := by
  simp [translateL]

theorem exists_spread [IsAbelianVariety K J] (x : PtsAt J φ) :
    ∃ (M : Type u) (_ : Field M) (ρ : L →+* M) (ρ0 ρ0' : gptField J →+* M)
      (h0 : ρ0.comp (gptφ J) = ρ.comp φ) (h0' : ρ0'.comp (gptφ J) = ρ.comp φ),
      PtsAt.map J ρ rfl x * PtsAt.map J ρ0 h0 (gptξ J) = PtsAt.map J ρ0' h0' (gptξ J) := by
  haveI hZ : IsIntegral (J ⊗ XL φ).left := by
    letI : Algebra K L := φ.toAlgebra
    exact (geometricallyIntegral_iff_isIntegral_pullback J.hom).1 inferInstance L
  haveI : Surjective (fst J (XL φ)).left := by
    have : Surjective (Spec.map (CommRingCat.ofHom φ)) :=
      ⟨fun y => ⟨(default : Spec (.of L)), Subsingleton.elim _ _⟩⟩
    show Surjective (pullback.fst J.hom (Spec.map (CommRingCat.ofHom φ)))
    infer_instance
  let Z := J ⊗ XL φ
  let ζ : Z.left := genericPoint Z.left
  let q : Z ⟶ J := translateL φ x ≫ fst J (XL φ)
  haveI : Surjective q.left := by
    show Surjective ((translateL φ x).left ≫ (fst J (XL φ)).left)
    infer_instance
  obtain ⟨ρ0c, hρ0c⟩ := exists_function_field_map (fst J (XL φ)).left
  obtain ⟨ρ0'c, hρ0'c⟩ := exists_function_field_map q.left
  let g : Spec (Z.left.residueField (genericPoint Z.left)) ⟶ Z.left :=
    Z.left.fromSpecResidueField (genericPoint Z.left)
  let ρ : L →+* (Z.left.residueField (genericPoint Z.left)) :=
    (Spec.preimage (g ≫ (snd J (XL φ)).left)).hom
  have hρ : Spec.map (CommRingCat.ofHom ρ) = g ≫ (snd J (XL φ)).left :=
    Spec.map_preimage (g ≫ (snd J (XL φ)).left)
  have hψ : Spec.map (CommRingCat.ofHom (ρ.comp φ)) = g ≫ Z.hom := by
    rw [show CommRingCat.ofHom (ρ.comp φ) = CommRingCat.ofHom φ ≫ CommRingCat.ofHom ρ from rfl,
      Spec.map_comp, hρ, Category.assoc]
    congr 1
    exact Over.w (snd J (XL φ))
  have h0 : ρ0c.hom.comp (gptφ J) = ρ.comp φ := by
    apply ringHom_eq_of_spec_eq
    rw [hψ, show CommRingCat.ofHom (ρ0c.hom.comp (gptφ J)) =
      CommRingCat.ofHom (gptφ J) ≫ ρ0c from rfl, Spec.map_comp, gpt_spec, ← Category.assoc,
      ← hρ0c, Category.assoc, Over.w (fst J (XL φ))]
  have h0' : ρ0'c.hom.comp (gptφ J) = ρ.comp φ := by
    apply ringHom_eq_of_spec_eq
    rw [hψ, show CommRingCat.ofHom (ρ0'c.hom.comp (gptφ J)) =
      CommRingCat.ofHom (gptφ J) ≫ ρ0'c from rfl, Spec.map_comp, gpt_spec, ← Category.assoc,
      ← hρ0'c, Category.assoc, Over.w q]
  refine ⟨_, inferInstance, ρ, ρ0c.hom, ρ0'c.hom, h0, h0', ?_⟩
  let G : Over.mk (Spec.map (CommRingCat.ofHom (ρ.comp φ))) ⟶ Z := Over.homMk g (by
    simpa using hψ.symm)
  have hGf : G ≫ fst J (XL φ) = PtsAt.map J ρ0c.hom h0 (gptξ J) := by
    apply Over.OverMorphism.ext
    simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom,
      Over.homMk_left, gptξ, G]
    exact hρ0c
  have hGq : G ≫ q = PtsAt.map J ρ0'c.hom h0' (gptξ J) := by
    apply Over.OverMorphism.ext
    simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom,
      Over.homMk_left, gptξ, G]
    exact hρ0'c
  have hGs : G ≫ snd J (XL φ) = ptsHom ρ (rfl : ρ.comp φ = ρ.comp φ) := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, ptsHom, Over.homMk_left, G]
    exact hρ.symm
  have e : PtsAt.map J ρ rfl x = G ≫ snd J (XL φ) ≫ x := by
    rw [← Category.assoc, hGs]; rfl
  rw [e, ← hGf, ← hGq, ← MonObj.comp_mul]
  congr 1
  exact (translateL_fst φ x).symm

end Spread


section Data

variable {K : Type u} [Field K] (J : Over (Spec (CommRingCat.of K))) [GrpObj J]
  [IsAbelianVariety K J]

/-- The canonical generic point datum of an abelian variety. -/
def genericData : GenericData J where
  L0 := gptField J
  φ0 := gptφ J
  ξ := gptξ J
  spread := fun φ x => exists_spread φ x

end Data

end KLOS.Neron.Spec

end
