module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadPairProofAux1

set_option maxSynthPendingDepth 3

/-!
# (S3) auxiliary: the point isomorphism `B₁(R) ≃* B'(R)`

`B₁ = (B₀)_{k₂}`, `B' ≅ (B₀)_L`.  `ePts` is the composite of `pullProj` (from `B₁` to `B₀`),
`pullLift` (from `B₀` to `(B₀)_L`) and the isomorphism `f : (B₀)_L ⟶ B'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent

theorem comp_comp_incl {K M L R : Type u} [CommRing K] [CommRing M] [CommRing L] [CommRing R]
    (i : K →+* L) (j : K →+* M) (c : M →+* L) (hc : c.comp j = i) (θ : L →+* R) :
    (θ.comp c).comp j = θ.comp i := by
  rw [RingHom.comp_assoc, hc]

variable {K M L R : Type u} [CommRing K] [CommRing M] [CommRing L] [CommRing R]
  (i : K →+* L) (j : K →+* M) (c : M →+* L) (hc : c.comp j = i)
  (B₀ : Over (Spec (CommRingCat.of K))) [GrpObj B₀]
  {B' : Over (Spec (CommRingCat.of L))} [GrpObj B']
  (f : BbcG i B₀ ⟶ B') [IsMonHom f] [IsIso f]

include hc

/-- The point isomorphism `(B₀)_M(R) ≃* B'(R)` over `θ : L → R`. -/
def ePts (θ : L →+* R) : PtsAt (BbcG j B₀) (θ.comp c) ≃* PtsAt B' θ where
  toFun x := pullLift i B₀ θ rfl (pullProj j B₀ (θ.comp c) (comp_comp_incl i j c hc θ) x) ≫ f
  invFun y := pullLift j B₀ (θ.comp c) (comp_comp_incl i j c hc θ) (pullProj i B₀ θ rfl (y ≫ inv f))
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by
    rw [pullProj_mul, pullLift_mul, MonObj.mul_comp]

theorem ePts_map {R' : Type u} [CommRing R'] (θ : L →+* R) (ρ : R →+* R') (θ' : L →+* R')
    (hθ : ρ.comp θ = θ') (h' : ρ.comp (θ.comp c) = θ'.comp c) (x : PtsAt (BbcG j B₀) (θ.comp c)) :
    ePts i j c hc B₀ f θ' (PtsAt.map (BbcG j B₀) ρ h' x) =
      PtsAt.map B' ρ hθ (ePts i j c hc B₀ f θ x) := by
  subst hθ
  simp only [ePts, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [pullProj_map j B₀ _ (comp_comp_incl i j c hc θ) ρ _ h' _ (comp_comp_incl i j c hc (ρ.comp θ)) rfl]
  rw [pullLift_map i B₀ θ rfl ρ _ rfl _ rfl (by rfl)]
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Category.assoc]

end KLOS.Descent

end
