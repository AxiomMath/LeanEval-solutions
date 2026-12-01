module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cG1c
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# G1c: two `M`-points of a scheme locally of finite type over `A` descend to a field essentially
of finite type over `A` (inside `M`, containing the image of a finitely generated `A`-algebra `B`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron.Spec.R2

theorem exists_descent_pts {A : Type u} [CommRing A] (J : Over (Spec (CommRingCat.of A)))
    [GrpObj J] [LocallyOfFiniteType J.hom] {B : Type u} [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] {M : Type u} [Field M] (β : B →+* M)
    (b b' : PtsAt J (β.comp (algebraMap A B))) :
    ∃ (L : Type u) (_ : Field L) (ρ : L →+* M) (β₁ : B →+* L) (hβ : ρ.comp β₁ = β)
      (b₁ b₁' : PtsAt J (β₁.comp (algebraMap A B))),
      EssFT (β₁.comp (algebraMap A B)) ∧
      PtsAt.map J ρ (by rw [← hβ]; rfl) b₁ = b ∧ PtsAt.map J ρ (by rw [← hβ]; rfl) b₁' = b' := by
  letI : Algebra A M := (β.comp (algebraMap A B)).toAlgebra
  have hbq : ∀ c : PtsAt J (β.comp (algebraMap A B)), c.left ≫ J.hom =
      Spec.map (CommRingCat.ofHom (β.comp (algebraMap A B))) := fun c => Over.w c
  obtain ⟨R, _, _, hR, θ, j, hθ, hj, hbj⟩ := exists_affine_factor J.hom (β.comp (algebraMap A B)) b.left (hbq b)
  obtain ⟨R', _, _, hR', θ', j', hθ', hj', hbj'⟩ := exists_affine_factor J.hom (β.comp (algebraMap A B)) b'.left (hbq b')
  let βa : B →ₐ[A] M := { β with commutes' := fun a => rfl }
  let θa : R →ₐ[A] M := { θ with commutes' := fun a => congrArg (· a) hθ }
  let θa' : R' →ₐ[A] M := { θ' with commutes' := fun a => congrArg (· a) hθ' }
  obtain ⟨L, _, alg, ρ, ι, ι', β₁, h1, h2, h3, hess⟩ := exists_field_of_fg βa θa θa'
  have hβ : ρ.toRingHom.comp β₁.toRingHom = β := congrArg (fun m : B →ₐ[A] M => m.toRingHom) h3
  have hc : β₁.toRingHom.comp (algebraMap A B) = algebraMap A L := by
    ext a; exact β₁.commutes a
  have hw : ∀ (R₀ : Type u) [CommRing R₀] [Algebra A R₀] (ι₀ : R₀ →ₐ[A] L)
      (j₀ : Spec (CommRingCat.of R₀) ⟶ J.left),
      j₀ ≫ J.hom = Spec.map (CommRingCat.ofHom (algebraMap A R₀)) →
      (Spec.map (CommRingCat.ofHom ι₀.toRingHom) ≫ j₀) ≫ J.hom =
        Spec.map (CommRingCat.ofHom (β₁.toRingHom.comp (algebraMap A B))) := by
    intro R₀ _ _ ι₀ j₀ hj₀
    rw [Category.assoc, hj₀, ← Spec.map_comp, hc]
    congr 2
    ext a; exact (ι₀.commutes a)
  refine ⟨L, inferInstance, ρ.toRingHom, β₁.toRingHom, hβ,
    Over.homMk (Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ j) (hw R ι j hj),
    Over.homMk (Spec.map (CommRingCat.ofHom ι'.toRingHom) ≫ j') (hw R' ι' j' hj'), ?_, ?_, ?_⟩
  · have e : (β₁.toRingHom.comp (algebraMap A B)) = algebraMap A L := hc
    have e2 : (algebraMap A L).toAlgebra = alg := Algebra.algebra_ext _ _ (fun _ => rfl)
    unfold EssFT
    rw [e, e2]; exact hess
  · apply Over.OverMorphism.ext
    simp only [PtsAt.map, ptsHom, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left,
      Over.homMk_left]
    rw [← Category.assoc, ← Spec.map_comp, hbj]
    congr 2
    exact congrArg CommRingCat.ofHom (congrArg (fun m : R →ₐ[A] M => m.toRingHom) h1)
  · apply Over.OverMorphism.ext
    simp only [PtsAt.map, ptsHom, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left,
      Over.homMk_left]
    rw [← Category.assoc, ← Spec.map_comp, hbj']
    congr 2
    exact congrArg CommRingCat.ofHom (congrArg (fun m : R' →ₐ[A] M => m.toRingHom) h2)

end KLOS.Neron.Spec.R2

end
