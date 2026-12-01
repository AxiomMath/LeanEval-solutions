module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.FibreRigidity

set_option maxSynthPendingDepth 3

/-!
# A homomorphism `C ×ₖ U ⟶ 𝒥` that is finite on a rational fibre is finite over a neighbourhood
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry MonObj
open scoped CategoryTheory.Obj

namespace KLOS.AV

variable {k : Type u} [Field k] {U : Over (Spec (.of k))} (u₀ : Spec (.of k) ⟶ U.left)
  (hu : u₀ ≫ U.hom = 𝟙 _) {C : Over (Spec (.of k))} [GrpObj C] {𝒥 : Over U.left} [GrpObj 𝒥]

/-- Points of `C ×ₖ U` over `u₀` are determined by their `C`-coordinate. -/
theorem eq_fibreSec_fst (p : ↑(pullback C.hom U.hom))
    (hp : pullback.snd C.hom U.hom p = u₀ (IsLocalRing.closedPoint k)) :
    p = fibreSec U.hom u₀ hu C (pullback.fst C.hom U.hom p) := by
  obtain ⟨x, hx⟩ := Rigidity.exists_eq_lift_of_snd_eq C.hom U.hom u₀ hu
    (IsLocalRing.closedPoint k) p hp
  have hfst : pullback.fst C.hom U.hom p = x := by
    rw [hx, ← Scheme.Hom.comp_apply, pullback.lift_fst]; rfl
  rw [hfst]
  exact hx

theorem finite_preimage_comp_closedImmersion {X Y Z : Scheme.{u}} (φ : X ⟶ Y) [IsFinite φ]
    (j : Y ⟶ Z) [IsClosedImmersion j] (z : Z) : ((φ ≫ j : X ⟶ Z) ⁻¹' {z}).Finite :=
  Scheme.Hom.finite_preimage_singleton (φ ≫ j) z

theorem fibreHom_left_comp_fst (σ : (Over.pullback U.hom).obj C ⟶ 𝒥) :
    (fibreHom u₀ hu σ).left ≫ pullback.fst 𝒥.hom u₀ = fibreSec U.hom u₀ hu C ≫ σ.left := by
  unfold fibreHom
  rw [Over.comp_left, Category.assoc, pullbackMap_left_fst, ← Category.assoc,
    fibreComp_inv_left, fibreCompInv_fst]

include hu in
theorem isClosedImmersion_fst_fibre [IsSeparated U.hom] :
    IsClosedImmersion (pullback.fst 𝒥.hom u₀) := by
  haveI : IsClosedImmersion (u₀ ≫ U.hom) := by rw [hu]; infer_instance
  haveI : IsClosedImmersion u₀ := IsClosedImmersion.of_comp u₀ U.hom
  infer_instance

theorem finite_preimage_of_isFinite_fibre [IsSeparated U.hom]
    (σ : (Over.pullback U.hom).obj C ⟶ 𝒥) (hfin : IsFinite (fibreHom u₀ hu σ).left)
    (x : ↑(pullback C.hom U.hom))
    (hx : pullback.snd C.hom U.hom x = u₀ (IsLocalRing.closedPoint k)) :
    (σ.left ⁻¹' {σ.left x}).Finite := by
  haveI := isClosedImmersion_fst_fibre u₀ hu (𝒥 := 𝒥)
  haveI := hfin
  have hT := finite_preimage_comp_closedImmersion (fibreHom u₀ hu σ).left (pullback.fst 𝒥.hom u₀)
    (σ.left x)
  rw [fibreHom_left_comp_fst] at hT
  have hw : ∀ p, 𝒥.hom (σ.left p) = pullback.snd C.hom U.hom p := fun p =>
    congrArg (fun m => m p) (Over.w σ)
  have hS : ∀ p, p ∈ σ.left ⁻¹' {σ.left x} → p = fibreSec U.hom u₀ hu C
      (pullback.fst C.hom U.hom p) := fun p hp => by
    apply eq_fibreSec_fst u₀ hu
    have hp' : σ.left p = σ.left x := hp
    exact ((hw p).symm.trans ((congrArg 𝒥.hom hp').trans (hw x))).trans hx
  refine Set.Finite.of_finite_image (f := pullback.fst C.hom U.hom) (hT.subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : σ.left p = σ.left x := hp
    show (fibreSec U.hom u₀ hu C ≫ σ.left) (pullback.fst C.hom U.hom p) = σ.left x
    rw [Scheme.Hom.comp_apply, ← hS p hp, hp']
  · intro p hp p' hp' h
    rw [hS p hp, hS p' hp', h]

theorem exists_isFinite_near [IsProper C.hom] [IsSeparated U.hom] [IsSeparated 𝒥.hom]
    (σ : (Over.pullback U.hom).obj C ⟶ 𝒥) (hfin : IsFinite (fibreHom u₀ hu σ).left) :
    ∃ W : U.left.Opens, Nonempty W ∧ IsFinite (σ.left ∣_ (𝒥.hom ⁻¹ᵁ W)) := by
  have hw : ∀ p, 𝒥.hom (σ.left p) = pullback.snd C.hom U.hom p := fun p =>
    congrArg (fun m => m p) (Over.w σ)
  haveI h0 : IsProper (pullback.snd C.hom U.hom) := inferInstance
  haveI : IsProper σ.left := by
    have : IsProper (σ.left ≫ 𝒥.hom) := by rw [Over.w σ]; exact h0
    exact IsProper.of_comp σ.left 𝒥.hom
  let Bad : Set ↑((Over.pullback U.hom).obj C).left := (SetLike.coe σ.left.quasiFiniteLocus)ᶜ
  have hBad : IsClosed Bad := σ.left.quasiFiniteLocus.isOpen.isClosed_compl
  have hT : IsClosed ((pullback.snd C.hom U.hom) '' Bad) :=
    (pullback.snd C.hom U.hom).isClosedMap _ hBad
  let W : U.left.Opens := ⟨_, hT.isOpen_compl⟩
  refine ⟨W, ?_, ?_⟩
  · refine ⟨⟨u₀ (IsLocalRing.closedPoint k), ?_⟩⟩
    rintro ⟨x, hx, hxu⟩
    have hfinite := finite_preimage_of_isFinite_fibre u₀ hu σ hfin x hxu
    have : Finite (σ.left.fiber (σ.left x)) :=
      (σ.left.fiberHomeo (σ.left x)).finite_iff.mpr hfinite
    exact hx (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _))
  · suffices LocallyQuasiFinite (σ.left ∣_ (𝒥.hom ⁻¹ᵁ W)) from
      .of_isProper_of_locallyQuasiFinite _
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    ext x
    have : σ.left.QuasiFiniteAt ((σ.left ⁻¹ᵁ (𝒥.hom ⁻¹ᵁ W)).ι x) := by
      by_contra H
      exact x.2 ⟨_, H, (hw _).symm⟩
    rw [← Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion, ← morphismRestrict_ι,
      Scheme.Hom.quasiFiniteAt_comp_iff] at this
    simpa

end KLOS.AV

end
