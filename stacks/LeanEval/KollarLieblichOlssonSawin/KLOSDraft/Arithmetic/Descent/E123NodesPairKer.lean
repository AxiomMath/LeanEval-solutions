module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Conc
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpecK
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123NodesBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Model
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Sections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceKerPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrictAux3

set_option maxSynthPendingDepth 3

/-!
# Finite kernel of the restricted trace map `gresτ`

Split from `E123NodesPair.lean` (which cannot be built before the Lang–Néron import cycle is cut).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

section Gen

variable {Fb K' R : Type u} [Field Fb] [Field K'] [CommRing R] [Algebra Fb R] [Algebra R K']
  [Algebra Fb K'] [IsScalarTower Fb R K']

/-- **Finite kernel.** Let `R` be a domain with fraction field `K'`, `J₁` a group scheme
over `R`, `J₂` a group scheme over `K'` identified with `J₁ ⊗ K'`, and `τ₀ : B_R ⟶ J₁` a
homomorphism with finite generic kernel.  Then the restricted `τ = gresτ τ₀ : B_{K'} ⟶ J₂`
has `Finite (ker trF τ)`.
Proof: `x ∈ ker trF τ` gives `z_x : Spec K' ⟶ B_R` with `z_x ≫ τ₀ = 0_{K'}`; these lie over the
generic point, hence over the open `W` where `τ₀` is finite (`FiniteGenericKernel`), so there are
finitely many (`finite_points_of_isFinite`, `FinitePoints.lean`), and `x ↦ z_x` is injective
(`pts_map_injective'`). -/
theorem finite_ker_gresτ [IsFractionRing R K']
    {B : Over (Spec (CommRingCat.of Fb))} [GrpObj B]
    {J₁ : Over (Spec (CommRingCat.of R))} [GrpObj J₁]
    {J₂ : Over (Spec (CommRingCat.of K'))} [GrpObj J₂]
    (e : J₂ ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K')))).obj J₁)
    [IsMonHom e.hom] (τ₀ : (baseChangeFun Fb R).obj B ⟶ J₁) [IsMonHom τ₀]
    (τ : (baseChangeFun Fb K').obj B ⟶ J₂) [IsMonHom τ]
    (hτ' : τ = gresτ (Spec.map (CommRingCat.ofHom (algebraMap R K'))) (specStruct Fb R)
      (specStruct Fb K') (specK_comp Fb K' R) e τ₀)
    (hτ : FiniteGenericKernel (U := Over.mk (specStruct Fb R)) τ₀) :
    Finite (trF τ).ker := by
  classical
  haveI : IsDomain R := (IsFractionRing.injective R K').isDomain (algebraMap R K')
  subst hτ'
  obtain ⟨W, hWne, hWfin⟩ := hτ
  obtain ⟨g0, hg0, hnv⟩ := exists_nonvanishing_of_open W (by
    obtain ⟨w⟩ := hWne
    exact ⟨w.1, w.2⟩)
  have hrange := hnv K' (algebraMap R K') (fun h => hg0 ((IsFractionRing.injective R K')
    (by rw [h, map_zero])))
  let ε : (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K' K'))) :
      Over (Spec (CommRingCat.of K'))) ⟶ J₂ := 1
  let u : Spec (CommRingCat.of K') ⟶ J₁.left := ε.left ≫ e.hom.left ≫ pullback.fst J₁.hom (Spec.map (CommRingCat.ofHom (algebraMap R K')))
  have hu : Set.range u ⊆ ((J₁.hom ⁻¹ᵁ W : J₁.left.Opens) : Set J₁.left) := by
    rintro _ ⟨y, rfl⟩
    show J₁.hom (u y) ∈ W
    have h1 : u ≫ J₁.hom = Spec.map (CommRingCat.ofHom (algebraMap R K')) := by
      have hε : ε.left ≫ J₂.hom = Spec.map (CommRingCat.ofHom (algebraMap K' K')) := Over.w ε
      have hε' : Spec.map (CommRingCat.ofHom (algebraMap K' K')) = 𝟙 _ := by
        rw [spec_algebraMap_self]
      have he : e.hom.left ≫ pullback.snd J₁.hom (Spec.map (CommRingCat.ofHom (algebraMap R K'))) = J₂.hom := Over.w e.hom
      have hc := pullback.condition (f := J₁.hom) (g := Spec.map (CommRingCat.ofHom (algebraMap R K')))
      simp only [u]
      rw [Category.assoc, Category.assoc, hc, reassoc_of% he, ← Category.assoc, hε, hε', Category.id_comp]
    rw [← Scheme.Hom.comp_apply, h1]
    exact hrange ⟨y, rfl⟩
  have hT := finite_points_of_isFinite τ₀.left (J₁.hom ⁻¹ᵁ W) hWfin K' u hu
  let q : ((baseChangeFun Fb K').obj B).left ⟶ ((baseChangeFun Fb R).obj B).left :=
    ((natIsoGen (Spec.map (CommRingCat.ofHom (algebraMap R K'))) (specStruct Fb R) (specStruct Fb K') (specK_comp Fb K' R)).hom.app B).left ≫
      pullback.fst _ (Spec.map (CommRingCat.ofHom (algebraMap R K')))
  refine Finite.of_injective
    (fun x : (trF (gresτ (Spec.map (CommRingCat.ofHom (algebraMap R K'))) (specStruct Fb R) (specStruct Fb K') (specK_comp Fb K' R) e τ₀)).ker =>
      (⟨(liftPt (A := K') (A' := K')
          (Additive.toMul (Pts.map (Algebra.ofId Fb K') x.1))).left ≫ q, ?_⟩ :
        {z : Spec (CommRingCat.of K') ⟶ ((baseChangeFun Fb R).obj B).left // z ≫ τ₀.left = u})) ?_
  · have hx := congrArg CategoryTheory.Over.Hom.left x.2
    have hx' : (liftPt (A := K') (A' := K')
          (Additive.toMul (Pts.map (Algebra.ofId Fb K') x.1))).left ≫
        (gresτ (Spec.map (CommRingCat.ofHom (algebraMap R K'))) (specStruct Fb R) (specStruct Fb K') (specK_comp Fb K' R) e τ₀).left = ε.left :=
      hx
    have hpb := (gresτ_isPullback (Spec.map (CommRingCat.ofHom (algebraMap R K'))) (specStruct Fb R) (specStruct Fb K') (specK_comp Fb K' R) e
      τ₀).w
    rw [Category.assoc, hpb, ← Category.assoc, hx']
  · intro x x' hxx
    have h1 := congrArg (fun z => z.1 ≫ pullback.fst B.hom (specStruct Fb R)) hxx
    simp only [q, Category.assoc, natIsoGen_fst, liftPt_left_fst] at h1
    apply Subtype.ext
    apply pts_map_injective' B K'
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    exact h1

end Gen

end KLOS.Descent.E123

end
