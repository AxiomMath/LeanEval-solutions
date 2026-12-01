module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# Commutativity of a group scheme from commutativity on points

A group object `X` over `Spec S` all of whose `T`-valued points commute (for every `S`-algebra
`T`) is a commutative monoid object. Used in the spreading-out argument for the weak
Mordell–Weil theorem.

## Main results
* `KLOS.MordellWeil.Weak.Spreading.isCommMonObj_of_pts_comm` : pointwise commutativity of
  `PtsAt X ψ` for all `ψ : S →+* T` implies `IsCommMonObj X`.
* `KLOS.MordellWeil.Weak.Spreading.isCommMonObj_map_iff` : for a monoidal functor `F` and group
  object `G`, commutativity of `F.obj G` is equivalent to `F` of the multiplication being
  braiding-invariant (with auxiliary `hom_ext_functor_prod`, `homEquiv_pullback_mul`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)

universe u

namespace KLOS.MordellWeil.Weak.Spreading

theorem isCommMonObj_of_pts_comm {S : Type u} [CommRing S] (X : Over (Spec (.of S))) [GrpObj X]
    (h : ∀ (T : Type u) [CommRing T] (ψ : S →+* T) (a b : PtsAt X ψ), a * b = b * a) :
    IsCommMonObj X := by
  refine ⟨?_⟩
  ext1
  refine (X ⊗ X).left.affineCover.hom_ext _ _ fun i => ?_
  let c := (X ⊗ X).left.affineCover
  let g : Spec Γ(c.X i, ⊤) ⟶ (X ⊗ X).left := (c.X i).isoSpec.inv ≫ c.f i
  suffices H : g ≫ ((β_ X X).hom ≫ MonObj.mul).left = g ≫ (MonObj.mul : X ⊗ X ⟶ X).left by
    simp only [g, Category.assoc, Iso.cancel_iso_inv_left] at H
    exact H
  let φ := Spec.preimage (g ≫ (X ⊗ X).hom)
  have hφ : Spec.map φ = g ≫ (X ⊗ X).hom := Spec.map_preimage _
  let jj : (Over.mk (Spec.map φ) : Over (Spec (.of S))) ⟶ X ⊗ X :=
    Over.homMk g (by simpa using hφ.symm)
  have h2 := h _ φ.hom (jj ≫ fst X X) (jj ≫ snd X X)
  simp only [Hom.mul_def] at h2
  have e1 : lift (jj ≫ fst X X) (jj ≫ snd X X) = jj := by aesop_cat
  have e2 : lift (jj ≫ snd X X) (jj ≫ fst X X) = jj ≫ (β_ X X).hom := by aesop_cat
  rw [e1, e2] at h2
  have := congrArg (fun q => q.left) h2
  simp only [Over.comp_left] at this
  exact this.symm


/-- Maps into `F (G ⊗ G)` are detected by `F.map fst` and `F.map snd` for a monoidal functor. -/
theorem hom_ext_functor_prod {C D : Type*} [Category C] [Category D] [CartesianMonoidalCategory C]
    [CartesianMonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {Y : D} {G : C} (x y : Y ⟶ F.obj (G ⊗ G))
    (h1 : x ≫ F.map (fst G G) = y ≫ F.map (fst G G))
    (h2 : x ≫ F.map (snd G G) = y ≫ F.map (snd G G)) : x = y := by
  have hf : inv (Functor.LaxMonoidal.μ F G G) ≫ fst (F.obj G) (F.obj G) = F.map (fst G G) :=
    (IsIso.inv_comp_eq _).2 (Functor.Monoidal.μ_fst F G G).symm
  have hs : inv (Functor.LaxMonoidal.μ F G G) ≫ snd (F.obj G) (F.obj G) = F.map (snd G G) :=
    (IsIso.inv_comp_eq _).2 (Functor.Monoidal.μ_snd F G G).symm
  rw [← cancel_mono (inv (Functor.LaxMonoidal.μ F G G))]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simpa [Category.assoc, hf] using h1
  · simpa [Category.assoc, hs] using h2

/-- Multiplication of points of a pullback group scheme corresponds, under the adjunction
`Over.map f ⊣ Over.pullback f`, to multiplication of points of the original group scheme. -/
theorem homEquiv_pullback_mul {S S' : Scheme.{u}} (f : S' ⟶ S) (G : Over S) [GrpObj G]
    (Y : Over S') (a b : Y ⟶ (Over.pullback f).obj G) :
    letI : GrpObj ((Over.pullback f).obj G) := ((Over.pullback f).mapGrp.obj (.mk G)).grp
    ((Over.mapPullbackAdj f).homEquiv Y G).symm (a * b) =
      ((Over.mapPullbackAdj f).homEquiv Y G).symm a * ((Over.mapPullbackAdj f).homEquiv Y G).symm b := by
  letI : GrpObj ((Over.pullback f).obj G) := ((Over.pullback f).mapGrp.obj (.mk G)).grp
  obtain ⟨u, rfl⟩ := ((Over.mapPullbackAdj f).homEquiv Y G).surjective a
  obtain ⟨v, rfl⟩ := ((Over.mapPullbackAdj f).homEquiv Y G).surjective b
  simp only [Equiv.symm_apply_apply]
  rw [Equiv.symm_apply_eq]
  set adj := Over.mapPullbackAdj f
  have key : lift (adj.homEquiv Y G u) (adj.homEquiv Y G v) ≫ Functor.LaxMonoidal.μ (Over.pullback f) G G =
      adj.homEquiv Y (G ⊗ G) (lift u v) := by
    refine hom_ext_functor_prod (Over.pullback f) _ _ ?_ ?_
    · rw [Category.assoc, Functor.Monoidal.μ_fst, lift_fst, ← Adjunction.homEquiv_naturality_right, lift_fst]
    · rw [Category.assoc, Functor.Monoidal.μ_snd, lift_snd, ← Adjunction.homEquiv_naturality_right, lift_snd]
  rw [Hom.mul_def, Hom.mul_def, Adjunction.homEquiv_naturality_right]
  show _ ≫ (Functor.LaxMonoidal.μ (Over.pullback f) G G ≫ (Over.pullback f).map MonObj.mul) = _
  rw [← Category.assoc, key]

/-- For a monoidal functor `F` between cartesian monoidal categories, the image `F G` of a group
object is commutative iff `F` identifies `μ` and `μ ∘ β`. -/
theorem isCommMonObj_map_iff {C D : Type*} [Category C] [Category D] [CartesianMonoidalCategory C]
    [BraidedCategory C] [CartesianMonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Monoidal]
    (G : C) [GrpObj G] :
    letI : GrpObj (F.obj G) := ((F.mapGrp.obj (.mk G))).grp
    F.map ((β_ G G).hom ≫ MonObj.mul) = F.map (MonObj.mul : G ⊗ G ⟶ G) ↔ IsCommMonObj (F.obj G) := by
  letI : GrpObj (F.obj G) := ((F.mapGrp.obj (.mk G))).grp
  have hμ : (MonObj.mul : F.obj G ⊗ F.obj G ⟶ F.obj G) =
      Functor.LaxMonoidal.μ F G G ≫ F.map MonObj.mul := rfl
  have hβ : Functor.LaxMonoidal.μ F G G ≫ F.map (β_ G G).hom =
      (β_ (F.obj G) (F.obj G)).hom ≫ Functor.LaxMonoidal.μ F G G := by
    refine hom_ext_functor_prod F _ _ ?_ ?_
    · rw [Category.assoc, ← F.map_comp, braiding_hom_fst, Functor.Monoidal.μ_snd, Category.assoc,
        Functor.Monoidal.μ_fst, braiding_hom_fst]
    · rw [Category.assoc, ← F.map_comp, braiding_hom_snd, Functor.Monoidal.μ_fst, Category.assoc,
        Functor.Monoidal.μ_snd, braiding_hom_snd]
  constructor
  · intro h
    refine ⟨?_⟩
    rw [hμ, ← Category.assoc, ← hβ, Category.assoc, ← F.map_comp, h]
  · intro h
    have := h.mul_comm
    rw [hμ, ← Category.assoc, ← hβ, Category.assoc, ← F.map_comp] at this
    exact (cancel_epi _).1 this

end KLOS.MordellWeil.Weak.Spreading
end
