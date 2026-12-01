module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.YonedaAffine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# Morphisms of group schemes from natural transformations of `PtsAt`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {K : Type u} [CommRing K] (X Y : Over (Spec (CommRingCat.of K))) [GrpObj X] [GrpObj Y]

section
variable {X Y}
variable (η : ∀ (R : Type u) [CommRing R] (θ : K →+* R), PtsAt X θ → PtsAt Y θ)

/-- the underlying scheme map of `η θ (x₀)` for a point `x₀ : Spec R ⟶ X.left` over `θ`. -/
def etaAux {R : Type u} [CommRing R] (x₀ : Spec (CommRingCat.of R) ⟶ X.left) (θ' : K →+* R)
    (h : Spec.map (CommRingCat.ofHom θ') = x₀ ≫ X.hom) : Spec (CommRingCat.of R) ⟶ Y.left :=
  (η R θ' (Over.homMk x₀ h.symm)).left

theorem etaAux_congr {R : Type u} [CommRing R] (x₀ : Spec (CommRingCat.of R) ⟶ X.left)
    {θ' θ'' : K →+* R} (e : θ' = θ'') (h : Spec.map (CommRingCat.ofHom θ') = x₀ ≫ X.hom)
    (h' : Spec.map (CommRingCat.ofHom θ'') = x₀ ≫ X.hom) :
    etaAux η x₀ θ' h = etaAux η x₀ θ'' h' := by
  subst e; rfl

/-- the structure ring map of a point. -/
def ptTheta {R : Type u} [CommRing R] (x₀ : Spec (CommRingCat.of R) ⟶ X.left) : K →+* R :=
  (Spec.preimage (x₀ ≫ X.hom)).hom

theorem spec_ptTheta {R : Type u} [CommRing R] (x₀ : Spec (CommRingCat.of R) ⟶ X.left) :
    Spec.map (CommRingCat.ofHom (ptTheta x₀)) = x₀ ≫ X.hom := Spec.map_preimage _

end

theorem exists_hom_of_pts_natTrans
    (η : ∀ (R : Type u) [CommRing R] (θ : K →+* R), PtsAt X θ → PtsAt Y θ)
    (nat : ∀ {R R' : Type u} [CommRing R] [CommRing R'] (θ : K →+* R) (θ' : K →+* R')
      (φ : R →+* R') (h : φ.comp θ = θ') (x : PtsAt X θ),
      η R' θ' (PtsAt.map X φ h x) = PtsAt.map Y φ h (η R θ x)) :
    ∃ ρ : X ⟶ Y, ∀ (R : Type u) [CommRing R] (θ : K →+* R) (x : PtsAt X θ), x ≫ ρ = η R θ x := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_hom_of_ring_natTrans (P := X.left) (Q := Y.left)
    (fun R _ x₀ => etaAux η x₀ (ptTheta x₀) (spec_ptTheta x₀)) (by
      intro R R' _ _ φ x₀
      have hθ : ptTheta (Spec.map (CommRingCat.ofHom φ) ≫ x₀) = φ.comp (ptTheta x₀) := by
        have h1 : Spec.map (CommRingCat.ofHom (ptTheta (Spec.map (CommRingCat.ofHom φ) ≫ x₀))) =
            Spec.map (CommRingCat.ofHom (φ.comp (ptTheta x₀))) := by
          rw [spec_ptTheta, show Spec.map (CommRingCat.ofHom (φ.comp (ptTheta x₀))) =
            Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (ptTheta x₀)) by
              rw [← Spec.map_comp]; rfl, spec_ptTheta, Category.assoc]
        exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
      rw [etaAux_congr η _ hθ _ ((congrArg (Spec.map ∘ CommRingCat.ofHom) hθ).symm.trans
        (spec_ptTheta _))]
      have := congrArg Over.Hom.left (nat (ptTheta x₀) (φ.comp (ptTheta x₀)) φ rfl
        (Over.homMk x₀ (spec_ptTheta x₀).symm))
      exact this)
  have hw : ρ₀ ≫ Y.hom = X.hom := by
    refine hom_ext_ring _ _ fun R _ x₀ => ?_
    rw [← Category.assoc, hρ₀]
    exact (Over.w (η R (ptTheta x₀) (Over.homMk x₀ (spec_ptTheta x₀).symm))).trans
      (spec_ptTheta x₀)
  refine ⟨Over.homMk ρ₀ hw, fun R _ θ x => ?_⟩
  apply Over.OverMorphism.ext
  have hx : Spec.map (CommRingCat.ofHom θ) = x.left ≫ X.hom := (Over.w x).symm
  have hθ : ptTheta x.left = θ := by
    have h1 : Spec.map (CommRingCat.ofHom (ptTheta x.left)) = Spec.map (CommRingCat.ofHom θ) :=
      (spec_ptTheta x.left).trans hx.symm
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  show x.left ≫ ρ₀ = (η R θ x).left
  rw [hρ₀, etaAux_congr η _ hθ _ hx]
  rfl

/-- Morphisms out of an object of `Over (Spec K)` into `Y` are determined by their values on
`Spec R`-points. -/
theorem hom_ext_pts {Z : Over (Spec (CommRingCat.of K))} (f g : Z ⟶ Y)
    (h : ∀ (R : Type u) [CommRing R] (θ : K →+* R)
      (z : (Over.mk (Spec.map (CommRingCat.ofHom θ)) : Over (Spec (CommRingCat.of K))) ⟶ Z),
      z ≫ f = z ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  refine hom_ext_ring _ _ fun R _ z₀ => ?_
  have hz : Spec.map (CommRingCat.ofHom (Spec.preimage (z₀ ≫ Z.hom)).hom) = z₀ ≫ Z.hom :=
    Spec.map_preimage _
  have := congrArg Over.Hom.left (h R (Spec.preimage (z₀ ≫ Z.hom)).hom (Over.homMk z₀ hz.symm))
  exact this

end KLOS.Descent
end
