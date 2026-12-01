module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.GDelta.MetrizableSpace

set_option maxSynthPendingDepth 3

/-!
# The rigidity lemma (point-set form)

Let `K` be algebraically closed, `X` a proper `K`-scheme, `Y` and `Z` separated `K`-schemes
locally of finite type, `Y ⊗ X` integral. If `F : Y ⊗ X ⟶ Z` is constant on the fibre over one
`K`-point `y₀` of `Y`, then `F (y, x)` does not depend on `x`.

The proof is the one of `AlgebraicGeometry.isCommMonObj_of_isProper_of_isIntegral_tensorObj_of_isAlgClosed`
(Mathlib, Andrew Yang and Christian Merten, Apache 2.0): Zariski's main theorem gives finiteness of
`F` on the fibres near `y₀`, hence constancy on the (irreducible) fibres, and a dense set of closed
points decides equality of morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.AV

variable {K : Type u} [Field K] [IsAlgClosed K]

-- both needed: Over/monoidal-product defeq (`lift`, `fst`, `Over.homMk`) relied on in the proof; tried removing each, 8+ errors
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- **Rigidity lemma.** -/
theorem rigidity_aux (X Y Z : Over (Spec (.of K))) [IsProper X.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType Y.hom] [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]
    [IsIntegral (Y ⊗ X).left]
    (F : Y ⊗ X ⟶ Z) (y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (z₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Z)
    (x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ X)
    (hF : ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ X, lift y₀ x ≫ F = z₀) :
    F = lift (fst Y X) (fst Y X ≫ toUnit Y ≫ x₀) ≫ F := by
  let S := Spec (.of K)
  let point : S := IsLocalRing.closedPoint K
  have hpoint : IsClosed {point} := isClosed_discrete _
  have : Nonempty Y.left := ⟨y₀.left point⟩
  have : Nonempty X.left := ⟨x₀.left point⟩
  have : LocallyOfFiniteType (Y ⊗ X).hom := by dsimp; infer_instance
  have : JacobsonSpace (Y ⊗ X).left := LocallyOfFiniteType.jacobsonSpace (Y := Spec _) (Y ⊗ X).hom
  have : Surjective X.hom := ⟨Function.surjective_to_subsingleton (α := X.left) (β := Spec _) _⟩
  have : IsProper (fst Y X).left := by dsimp; infer_instance
  have : Surjective (fst Y X).left := by dsimp; infer_instance
  have : IsSeparated (Y ⊗ Z).hom := by dsimp; infer_instance
  have : IsClosedImmersion y₀.left :=
    isClosedImmersion_of_comp_eq_id (Y := Spec (.of K)) Y.hom y₀.left (by simp)
  have : IsClosedImmersion (lift y₀ z₀).left :=
    isClosedImmersion_of_comp_eq_id (Y := Spec (.of K)) (Y ⊗ Z).hom (lift y₀ z₀).left (by simp)
  have : IsSeparated (fst Y Z).left := by dsimp; infer_instance
  have : LocallyOfFiniteType (fst Y Z).left := by dsimp; infer_instance
  let γ : Y ⊗ X ⟶ Y ⊗ Z := lift (fst _ _) F
  have : IsProper (γ.left ≫ (fst Y Z).left) := by simpa [γ]
  have : IsProper γ.left := .of_comp _ (fst Y Z).left
  have H : γ.left '' ((fst Y X).left ⁻¹' {y₀.left point}) ⊆ {(lift y₀ z₀).left point} := by
    rw [Set.image_subset_iff, ← Set.sdiff_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro H
    obtain ⟨c₀, ⟨hc₁, hc₂⟩, hc₃⟩ := nonempty_inter_closedPoints H <| by
      rw [Set.sdiff_eq_compl_inter, ← Set.image_singleton, ← Set.image_singleton]
      refine (IsOpen.isLocallyClosed ?_).inter (IsClosed.isLocallyClosed ?_)
      · exact (((lift y₀ z₀).left.isClosedMap _ hpoint).preimage γ.left.continuous).isOpen_compl
      · exact (y₀.left.isClosedMap _ hpoint).preimage (fst Y X).left.continuous
    obtain ⟨⟨c, hc⟩, e⟩ := (pointEquivClosedPoint (Y ⊗ X).hom).surjective ⟨c₀, hc₃⟩
    obtain rfl : c point = c₀ := congr(($e).1)
    let x : 𝟙_ (Over S) ⟶ X := Over.homMk c hc ≫ snd Y X
    let fc : 𝟙_ (Over S) ⟶ 𝟙_ (Over S) ⊗ X := lift (𝟙 _) x
    have : c ≫ pullback.fst Y.hom X.hom = y₀.left :=
      ext_of_apply_closedPoint_eq Y.hom (by simpa) (by simp) (by simpa)
    have H₁ : c = fc.left ≫ (y₀ ▷ X).left := by dsimp; ext <;> simp [fc, x, S, this]
    have H₂ : fc ≫ y₀ ▷ X ≫ γ = lift y₀ z₀ := by
      have : fc ≫ y₀ ▷ X = lift y₀ x := by ext1 <;> simp [fc]
      rw [← Category.assoc, this]
      ext1
      · simp [γ]
      · simp [γ, hF x]
    exact hc₂ <| by simp [H₁, H₂, ← Scheme.Hom.comp_apply, Category.assoc, ← Over.comp_left]
  obtain ⟨U, hηU, H⟩ := exists_finite_imageι_comp_morphismRestrict_of_finite_image_preimage
    γ.left (fst Y Z).left (y₀.left point) (by
      dsimp [-Scheme.Hom.comp_base, γ]
      simp only [pullback.lift_fst]
      exact (Set.finite_singleton _).subset H)
  have H (x : U) : ((pullback.fst Y.hom Z.hom) ⁻¹' {x.1} ∩ Set.range ⇑γ.left).Finite := by
    refine ((((γ.left.imageι ≫ (fst Y Z).left) ∣_ U).finite_preimage_singleton x).image
      (Scheme.Opens.ι _ ≫ γ.left.imageι)).subset ?_
    have : U.ι ⁻¹' {x.1} = {x} := by ext; simp
    rw [← this, ← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base,
      morphismRestrict_ι, ← Category.assoc, Scheme.Hom.comp_base (_ ≫ _) (fst Y Z).left,
      TopCat.coe_comp, Set.preimage_comp, Set.image_preimage_eq_inter_range]
    simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
    dsimp
    rw [Set.image_preimage_eq_inter_range, Scheme.IdealSheafData.range_subschemeι,
      Scheme.Hom.support_ker, ← Set.inter_assoc, ← Set.preimage_inter,
      Set.singleton_inter_of_mem x.2, IsClosed.closure_eq
      (by exact γ.left.isClosedMap.isClosed_range)]
  let ρ : Y ⊗ X ⟶ Y ⊗ X := lift (fst Y X) (fst Y X ≫ toUnit Y ≫ x₀)
  ext1
  have : LocallyOfFiniteType (F.left ≫ Z.hom) := by rw [Over.w]; infer_instance
  refine ext_of_apply_eq Z.hom _
    ((fst Y X).left ⁻¹ᵁ U).isOpen.isLocallyClosed
    (((fst Y X).left ⁻¹ᵁ U).isOpen.dense ?_) ?_ ?_
  · exact .preimage ⟨_, hηU⟩ (fst Y X).left.surjective
  · intro y hyU hy
    have hx : IsClosed {(fst Y X).left y} := by simpa using (fst Y X).left.isClosedMap _ hy
    let yp : 𝟙_ _ ⟶ Y := Over.homMk (pointOfClosedPoint Y.hom _ hx) (by simp)
    let α : Y ⊗ X ⟶ Y ⊗ X := toUnit _ ≫ yp ⊗ₘ 𝟙 _
    have hirr : IsPreirreducible ((fst Y X).left ⁻¹' {(fst Y X).left y}) := by
      convert! ((IrreducibleSpace.isIrreducible_univ _).image α.left
        α.left.continuous.continuousOn).isPreirreducible
      rw [Over.tensorHom_left]
      simp [Set.range_comp, Scheme.Pullback.range_map, yp]
    have hfin : (γ.left '' ((fst Y X).left ⁻¹' {(fst Y X).left y})).Finite := by
      refine (H ⟨_, hyU⟩).subset ?_
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, ⟨z, rfl⟩⟩
      simpa [γ, ← Scheme.Hom.comp_apply, -Scheme.Hom.comp_base] using hz
    have key : γ.left y = γ.left (ρ.left y) :=
      subsingleton_image_closure_of_finite_of_isPreirreducible
        (hx.preimage (fst Y X).left.continuous).isLocallyClosed hirr γ.left.continuous
        γ.left.isClosedMap hfin ⟨y, subset_closure rfl, rfl⟩
        ⟨ρ.left y, subset_closure (by simp [ρ, ← Scheme.Hom.comp_apply, -Scheme.Hom.comp_base]),
          rfl⟩
    have hγ : γ ≫ snd Y Z = F := lift_snd _ _
    have e1 (w : (Y ⊗ X).left) : F.left w = (snd Y Z).left (γ.left w) := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hγ]
    rw [Over.comp_left, Scheme.Hom.comp_apply, e1 y, e1 (ρ.left y), key]
  · simp

end KLOS.AV

end
