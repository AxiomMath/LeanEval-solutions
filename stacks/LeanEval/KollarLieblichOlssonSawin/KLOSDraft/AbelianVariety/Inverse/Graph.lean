module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Inverse.KerTrivial
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Image
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny

set_option maxSynthPendingDepth 3

/-!
# The graph argument: `ψ ∘ φ = [n]` from `ker φ ⊆ A[n]` on points
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace KLOS.AV

variable {L : Type u} [Field L] {A B : Over (Spec (.of L))} [GrpObj A] [GrpObj B]

instance [IsProper A.hom] [IsProper B.hom] : IsProper (B ⊗ A).hom :=
  inferInstanceAs (IsProper (pullback.fst B.hom A.hom ≫ B.hom))

instance [LocallyOfFiniteType A.hom] [LocallyOfFiniteType B.hom] : LocallyOfFiniteType (B ⊗ A).hom :=
  inferInstanceAs (LocallyOfFiniteType (pullback.fst B.hom A.hom ≫ B.hom))

/-- The inverse of an isomorphism of group objects that is a homomorphism is a homomorphism. -/
instance isMonHom_inv {X Y : Over (Spec (.of L))} [GrpObj X] [GrpObj Y] (f : X ⟶ Y) [IsIso f]
    [IsMonHom f] : IsMonHom (inv f) := by
  refine ⟨?_, ?_⟩
  · rw [← cancel_mono f]
    simp [IsMonHom.one_hom]
  · rw [← cancel_mono f]
    simp [IsMonHom.mul_hom, ← tensorHom_comp_tensorHom]

variable [CharZero L] [IsCommMonObj A] [IsAbelianVariety L A] [IsAbelianVariety L B]
  (Ω : Type u) [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]

theorem exists_inverse_of_points (φ : A ⟶ B) [IsIsogeny φ] (n : ℤ)
    (hn : ∀ a : Spec (.of Ω) ⟶ A.left, a ≫ A.hom = specΩ Ω → a ≫ φ.left = specΩ Ω ≫ unitSec B →
      a ≫ (mulN A n).left = specΩ Ω ≫ unitSec A) :
    ∃ (ψ : B ⟶ A) (_ : IsMonHom ψ), φ ≫ ψ = mulN A n := by
  haveI : IsProper A.hom := inferInstance
  haveI : IsProper B.hom := inferInstance
  haveI : IsSeparated B.hom := inferInstance
  haveI : LocallyOfFiniteType A.hom := inferInstance
  haveI : LocallyOfFiniteType B.hom := inferInstance
  let g : A ⟶ B ⊗ A := lift φ (mulN A n)
  obtain ⟨gΓ, hi, hp⟩ := exists_grpObj_image g
  letI := gΓ
  let Γ := imageObj g
  let i : Γ ⟶ B ⊗ A := imageHom g
  let p : A ⟶ Γ := toImageHom g
  haveI : IsMonHom i := hi
  haveI : IsMonHom p := hp
  let pr : Γ ⟶ B := i ≫ fst B A
  have hsurj : Function.Surjective p.left := toImageHom_surjective g
  have hpp : p ≫ pr = φ := by
    change toImageHom g ≫ imageHom g ≫ fst B A = φ
    rw [← Category.assoc, toImageHom_imageHom]
    simp [g]
  have hker : kerι pr = 1 := by
    refine kerι_eq_one Ω pr ?_
    intro q hq1 hq2
    obtain ⟨a, ha1, ha2⟩ := exists_point_lift Ω p q hq1
    have hφ : a ≫ φ.left = specΩ Ω ≫ unitSec B := by
      rw [← hpp, Over.comp_left, ← Category.assoc, ha2, hq2]
    have hgi : p ≫ i = g := toImageHom_imageHom g
    have hu1 : unitSec Γ ≫ i.left = unitSec (B ⊗ A) := by
      have := congr_arg (·.left) (IsMonHom.one_hom i)
      exact this
    have hu2 : unitSec (B ⊗ A) ≫ (fst B A).left = unitSec B := by
      have := congr_arg (·.left) (IsMonHom.one_hom (fst B A))
      exact this
    haveI : Mono i.left := inferInstanceAs (Mono (imageHom g).left)
    rw [← cancel_mono i.left, Category.assoc, hu1, ← ha2, Category.assoc, ← Over.comp_left, hgi]
    have hg1 : g.left ≫ pullback.fst B.hom A.hom = φ.left :=
      congr_arg (·.left) (lift_fst φ (mulN A n))
    have hg2 : g.left ≫ pullback.snd B.hom A.hom = (mulN A n).left :=
      congr_arg (·.left) (lift_snd φ (mulN A n))
    have hu2' : unitSec (B ⊗ A) ≫ pullback.fst B.hom A.hom = unitSec B := hu2
    have hu3 : unitSec (B ⊗ A) ≫ pullback.snd B.hom A.hom = unitSec A := by
      have := congr_arg (·.left) (IsMonHom.one_hom (snd B A))
      exact this
    apply Over.tensorObj_ext
    · change a ≫ g.left ≫ pullback.fst B.hom A.hom = _ ≫ pullback.fst B.hom A.hom
      rw [hg1, Category.assoc, hu2']
      exact hφ
    · change a ≫ g.left ≫ pullback.snd B.hom A.hom = _ ≫ pullback.snd B.hom A.hom
      rw [hg2, Category.assoc, hu3]
      exact hn a ha1 hφ
  haveI : Mono pr := mono_of_kerι_eq_one pr hker
  haveI : Mono pr.left := inferInstance
  haveI : IsProper pr.left := by
    have : IsProper (pr.left ≫ B.hom) := by rw [Over.w pr]; infer_instance
    exact IsProper.of_comp pr.left B.hom
  haveI : IsClosedImmersion pr.left :=
    (IsClosedImmersion.iff_isProper_and_mono pr.left).mpr ⟨inferInstance, inferInstance⟩
  haveI : Surjective pr.left := ⟨by
    have h : (p ≫ pr).left = φ.left := by rw [hpp]
    rw [Over.comp_left] at h
    have h2 : ⇑φ.left = ⇑pr.left ∘ ⇑p.left := by rw [← h]; rfl
    have hs : Function.Surjective ⇑φ.left := IsIsogeny.surjective
    rw [h2] at hs
    exact Function.Surjective.of_comp hs⟩
  haveI : IsReduced B.left := inferInstance
  haveI : IsIso pr.left := isIso_of_isClosedImmersion_of_surjective pr.left
  haveI : IsIso ((Over.forget (Spec (.of L))).map pr) :=
    inferInstanceAs (IsIso pr.left)
  haveI : IsIso pr := isIso_of_reflects_iso pr (Over.forget (Spec (.of L)))
  refine ⟨inv pr ≫ i ≫ snd B A, inferInstance, ?_⟩
  rw [← hpp, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, show p ≫ i = g from
    toImageHom_imageHom g]
  exact lift_snd φ (mulN A n)

end KLOS.AV

end
