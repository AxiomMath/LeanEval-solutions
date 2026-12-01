module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.ImageScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.SubGrp
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny

set_option maxSynthPendingDepth 3

/-!
# The scheme-theoretic image of a homomorphism, as an object over `Spec L`
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry MonObj

namespace KLOS.AV

variable {S : Scheme.{u}} {A B : Over S} (φ : A ⟶ B)

/-- The scheme-theoretic image of `φ.left`, as an object over `S`. -/
def imageObj : Over S := Over.mk (φ.left.imageι ≫ B.hom)

/-- `φ` factors as `toImageHom φ ≫ imageHom φ`. -/
def toImageHom : A ⟶ imageObj φ := Over.homMk φ.left.toImage (by simp [imageObj])

/-- The closed immersion of the image. -/
def imageHom : imageObj φ ⟶ B := Over.homMk φ.left.imageι (by simp [imageObj])

@[simp] lemma toImageHom_imageHom : toImageHom φ ≫ imageHom φ = φ := by
  ext
  exact φ.left.toImage_imageι

instance : IsClosedImmersion (imageHom φ).left := inferInstanceAs (IsClosedImmersion φ.left.imageι)

instance : Mono (imageHom φ) := by
  haveI : Mono (imageHom φ).left := inferInstanceAs (Mono φ.left.imageι)
  exact Over.mono_of_mono_left _

instance [QuasiCompact φ.left] : IsSchemeTheoreticallyDominant (toImageHom φ).left :=
  inferInstanceAs (IsSchemeTheoreticallyDominant φ.left.toImage)

instance [QuasiCompact φ.left] : QuasiCompact (toImageHom φ).left :=
  inferInstanceAs (QuasiCompact φ.left.toImage)

/-- Lifting in `Over S` through the image along a scheme-theoretically dominant morphism. -/
theorem exists_lift_imageHom {W X : Over S} (q : W ⟶ X) [IsSchemeTheoreticallyDominant q.left]
    (u : X ⟶ B) (v : W ⟶ imageObj φ) (h : q ≫ u = v ≫ imageHom φ) :
    ∃ m : X ⟶ imageObj φ, m ≫ imageHom φ = u := by
  obtain ⟨m, hm⟩ := exists_lift_of_isSchemeTheoreticallyDominant q.left u.left v.left
    (imageHom φ).left (congr_arg (·.left) h)
  refine ⟨Over.homMk m ?_, ?_⟩
  · have := Over.w u
    change m ≫ (imageHom φ).left ≫ B.hom = X.hom
    rw [← Category.assoc, hm]; exact this
  · ext; exact hm

end KLOS.AV

end
