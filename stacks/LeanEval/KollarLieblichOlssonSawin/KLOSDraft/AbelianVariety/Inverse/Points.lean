module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.ImageScheme
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

set_option maxSynthPendingDepth 3

/-!
# Detecting equality of morphisms, and lifting points, over an algebraically closed field

Let `L` be a field and `Ω ⊇ L` an algebraically closed extension; `specΩ : Spec Ω ⟶ Spec L`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace KLOS.AV

variable {L : Type u} [Field L] (Ω : Type u) [Field Ω] [Algebra L Ω]

/-- The structure morphism `Spec Ω ⟶ Spec L`. -/
abbrev specΩ : Spec (.of Ω) ⟶ Spec (.of L) := Spec.map (CommRingCat.ofHom (algebraMap L Ω))

variable [IsAlgClosed Ω]

/-- Two morphisms `u v : T ⟶ H` over `Spec L`, from a scheme whose base change to `Ω` is reduced
and to a scheme separated and locally of finite type over `L`, agree if they agree on all
`Ω`-points of `T`. -/
theorem hom_ext_of_points {T H : Over (Spec (.of L))} (u v : T ⟶ H)
    [IsSeparated H.hom] [LocallyOfFiniteType H.hom] [LocallyOfFiniteType T.hom]
    (hT : IsReduced (pullback T.hom (specΩ Ω)))
    (hpts : ∀ a : Spec (.of Ω) ⟶ T.left, a ≫ T.hom = specΩ Ω → a ≫ u.left = a ≫ v.left) :
    u = v := by
  have hu := Over.w u
  have hv := Over.w v
  let fu : pullback T.hom (specΩ Ω) ⟶ pullback H.hom (specΩ Ω) :=
    pullback.map T.hom (specΩ Ω) H.hom (specΩ Ω) u.left (𝟙 _) (𝟙 _) (by simp [hu]) (by simp)
  let fv : pullback T.hom (specΩ Ω) ⟶ pullback H.hom (specΩ Ω) :=
    pullback.map T.hom (specΩ Ω) H.hom (specΩ Ω) v.left (𝟙 _) (𝟙 _) (by simp [hv]) (by simp)
  have hfi : fu ≫ pullback.snd H.hom (specΩ Ω) = fv ≫ pullback.snd H.hom (specΩ Ω) := by
    simp [fu, fv]
  have hfe : fu = fv := by
    haveI : LocallyOfFiniteType (fu ≫ pullback.snd H.hom (specΩ Ω)) := by
      simp only [fu, pullback_map_snd, Category.comp_id]; infer_instance
    refine ext_of_apply_eq (pullback.snd H.hom (specΩ Ω)) Set.univ ?_ dense_univ ?_ hfi
    · exact isOpen_univ.isLocallyClosed
    · intro x _ hx
      let a' := pointOfClosedPoint (pullback.snd T.hom (specΩ Ω)) x hx
      have ha' : a' ≫ pullback.snd T.hom (specΩ Ω) = 𝟙 _ := pointOfClosedPoint_comp _ _ _
      have hxa : x = a' (IsLocalRing.closedPoint Ω) := (pointOfClosedPoint_apply _ _ _ _).symm
      have key : a' ≫ fu = a' ≫ fv := by
        apply pullback.hom_ext
        · have := hpts (a' ≫ pullback.fst T.hom (specΩ Ω)) (by
            rw [Category.assoc, pullback.condition, ← Category.assoc, ha', Category.id_comp])
          simpa [fu, fv, Category.assoc] using this
        · simp [fu, fv, Category.assoc]
      rw [hxa]
      have h := congr_arg (fun m : Spec (.of Ω) ⟶ pullback H.hom (specΩ Ω) =>
        m (IsLocalRing.closedPoint Ω)) key
      exact h
  have hepi : Epi (pullback.fst T.hom (specΩ Ω)) := by
    haveI : Flat (pullback.fst T.hom (specΩ Ω)) := inferInstance
    haveI : Surjective (pullback.fst T.hom (specΩ Ω)) := inferInstance
    exact Flat.epi_of_flat_of_surjective _
  ext
  rw [← cancel_epi (pullback.fst T.hom (specΩ Ω))]
  have h1 := congr_arg (· ≫ pullback.fst H.hom (specΩ Ω)) hfe
  simpa [fu, fv] using h1

/-- A surjective morphism `f : X ⟶ Y` over `Spec L` with `X` locally of finite type over `L`
is surjective on `Ω`-points, `Ω ⊇ L` algebraically closed. -/
theorem exists_point_lift {X Y : Over (Spec (.of L))} (f : X ⟶ Y) [Surjective f.left]
    [LocallyOfFiniteType X.hom] (y : Spec (.of Ω) ⟶ Y.left) (hy : y ≫ Y.hom = specΩ Ω) :
    ∃ x : Spec (.of Ω) ⟶ X.left, x ≫ X.hom = specΩ Ω ∧ x ≫ f.left = y := by
  have hf := Over.w f
  haveI : LocallyOfFiniteType f.left := by
    haveI : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [hf]; infer_instance
    exact locallyOfFiniteType_of_comp f.left Y.hom
  haveI : Surjective (pullback.snd f.left y) := inferInstance
  haveI : LocallyOfFiniteType (pullback.snd f.left y) := inferInstance
  haveI : JacobsonSpace (pullback f.left y : Scheme) := LocallyOfFiniteType.jacobsonSpace (pullback.snd f.left y)
  obtain ⟨p, hp⟩ := Surjective.surj (f := pullback.snd f.left y) (IsLocalRing.closedPoint Ω)
  have hne : ∃ x : (pullback f.left y : Scheme), IsClosed {x} := by
    by_contra h
    push_neg at h
    have h2 : closedPoints (pullback f.left y : Scheme) = ∅ := by
      ext z; simpa [mem_closedPoints_iff] using h z
    have := closure_closedPoints (X := (pullback f.left y : Scheme))
    rw [h2, closure_empty] at this
    exact absurd (this ▸ Set.mem_univ p) (Set.notMem_empty p)
  obtain ⟨x, hx⟩ := hne
  let a := pointOfClosedPoint (pullback.snd f.left y) x hx
  have ha : a ≫ pullback.snd f.left y = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  refine ⟨a ≫ pullback.fst f.left y, ?_, ?_⟩
  · rw [← hf, Category.assoc, pullback.condition_assoc, ← Category.assoc a,
      ha, Category.id_comp, hy]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, ha, Category.id_comp]

end KLOS.AV

end
