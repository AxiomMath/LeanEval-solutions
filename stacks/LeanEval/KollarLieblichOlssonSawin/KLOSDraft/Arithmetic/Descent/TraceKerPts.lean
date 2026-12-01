module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDKernel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FinitePoints

set_option maxSynthPendingDepth 3

/-!
# D-iv: finite generic kernel ⇒ finiteness of the kernel on `Ω₀`-points at the generic point

If `τ : B × Spec T ⟶ J'` is a morphism of `Spec T`-schemes which is finite over a nonempty open
`W ⊆ Spec T` (`FiniteGenericKernel`), `T` a domain, then for an injective `χ : T → Ω₀` into a field
the set of `x ∈ B(Ω₀)` with `τ(x) = 1` in `J'(Ω₀)` is finite.  (Algebraic closedness of `Ω₀` and
`IsMonHom τ` are not needed.)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron.Spec MonObj

universe u

namespace KLOS.Descent

theorem finite_kernel_pts {L T Ω₀ : Type u} [Field L] [CommRing T] [IsDomain T] [Algebra L T]
    [Field Ω₀] (B : Over (Spec (CommRingCat.of L))) [GrpObj B]
    (J' : Over (Spec (CommRingCat.of T))) [GrpObj J']
    (τ : (baseChangeFun L T).obj B ⟶ J')
    (hτ : FiniteGenericKernel (U := (Over.mk (specStruct L T) : Over (Spec (CommRingCat.of L))))
      (B := B) (𝒥 := J') τ)
    (θ : L →+* Ω₀) (χ : T →+* Ω₀) (hχ : Function.Injective χ)
    (hχθ : χ.comp (algebraMap L T) = θ) :
    letI : Algebra L Ω₀ := θ.toAlgebra
    letI : Algebra T Ω₀ := χ.toAlgebra
    haveI : IsScalarTower L T Ω₀ :=
      IsScalarTower.of_algebraMap_eq (fun c => (RingHom.congr_fun hχθ c).symm)
    Finite {x : PtsAt B θ // evalAt τ (x : constPts B Ω₀) = 1} := by
  letI : Algebra L Ω₀ := θ.toAlgebra
  letI : Algebra T Ω₀ := χ.toAlgebra
  haveI : IsScalarTower L T Ω₀ :=
    IsScalarTower.of_algebraMap_eq (fun c => (RingHom.congr_fun hχθ c).symm)
  obtain ⟨W, hWne, hWfin⟩ := hτ
  obtain ⟨g0, hg0, hnv⟩ := exists_nonvanishing_of_open W (by
    obtain ⟨w⟩ := hWne
    exact ⟨w.1, w.2⟩)
  have hrange := hnv Ω₀ χ (fun h => hg0 (hχ (by rw [h, map_zero])))
  have hη : η[J'].left ≫ J'.hom = 𝟙 (Spec (CommRingCat.of T)) := Over.w η[J']
  have hu : Set.range (Spec.map (CommRingCat.ofHom χ) ≫ η[J'].left) ⊆
      ((J'.hom ⁻¹ᵁ W : J'.left.Opens) : Set J'.left) := by
    rintro _ ⟨y, rfl⟩
    show J'.hom ((Spec.map (CommRingCat.ofHom χ) ≫ η[J'].left) y) ∈ W
    rw [← Scheme.Hom.comp_apply, Category.assoc, hη, Category.comp_id]
    exact hrange ⟨y, rfl⟩
  have hT := finite_points_of_isFinite τ.left (J'.hom ⁻¹ᵁ W) hWfin Ω₀
    (Spec.map (CommRingCat.ofHom χ) ≫ η[J'].left) hu
  refine Finite.of_injective
    (fun x : {x : PtsAt B θ // evalAt τ (x : constPts B Ω₀) = 1} =>
      (⟨(liftPt (x.1 : constPts B Ω₀)).left, ?_⟩ :
        {z : Spec (CommRingCat.of Ω₀) ⟶ ((baseChangeFun L T).obj B).left //
          z ≫ τ.left = Spec.map (CommRingCat.ofHom χ) ≫ η[J'].left})) ?_
  · have := congrArg CategoryTheory.Over.Hom.left x.2
    simp only [evalAt, Hom.one_def, Over.comp_left] at this
    rw [this]
    have hw := Over.w (SemiCartesianMonoidalCategory.toUnit
      (Over.mk (Spec.map (CommRingCat.ofHom χ)) : Over (Spec (CommRingCat.of T))))
    simp only [Over.mk_hom] at hw
    have hw' : (SemiCartesianMonoidalCategory.toUnit
      (Over.mk (Spec.map (CommRingCat.ofHom χ)) :
        Over (Spec (CommRingCat.of T)))).left = Spec.map (CommRingCat.ofHom χ) := by
      simpa using hw
    rw [hw']
  · intro x x' hxx
    have h1 : liftPt (x.1 : constPts B Ω₀) = liftPt (x'.1 : constPts B Ω₀) :=
      Over.OverMorphism.ext (congrArg Subtype.val hxx)
    have h2 := ((Over.mapPullbackAdj (specStruct L T)).homEquiv _ _).injective
      (by simpa [liftPt] using h1)
    haveI : IsIso (prHom (k := L) T Ω₀) := by
      have : IsIso (prHom (k := L) T Ω₀).left := by simp only [prHom, Over.homMk_left]; infer_instance
      haveI : IsIso ((Over.forget _).map (prHom (k := L) T Ω₀)) := this
      exact isIso_of_reflects_iso (prHom (k := L) T Ω₀) (Over.forget _)
    exact Subtype.ext (cancel_epi (prHom (k := L) T Ω₀) |>.mp h2)
