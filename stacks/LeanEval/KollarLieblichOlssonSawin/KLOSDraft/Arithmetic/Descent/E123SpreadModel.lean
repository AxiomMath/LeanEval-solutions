module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Wrapper
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadFields
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYoneda

set_option maxSynthPendingDepth 3

/-!
# The data needed to apply `spread_pair`: model, point iso, point-level pair (pieces (2) + (3))

(see `blueprint/B-descent-E123glue.md`)

* `modelPts0` : `𝒜₀(ψ ∘ R₀) ≃* A(ψ)` for `φ : 𝒜₀|_K ≅ A`, natural in `ψ : K → T`.
* `exists_pair_data` : the hypotheses of `spread_trace_pair_of_spread_pair` can be met: after
  shrinking the model `R₀` to `R = R₀[1/g]`, `𝒜 = 𝒜₀|_R`, there are `iot`, `hι`, `P'`, `hτ'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak
  KLOS.MordellWeil.Weak.Spreading

universe u

namespace KLOS.Descent.E123

section Model

variable {R₀ K : Type u} [CommRing R₀] [Field K] [Algebra R₀ K]
  (𝒜₀ : Over (Spec (CommRingCat.of R₀))) [GrpObj 𝒜₀]
  (A : Over (Spec (CommRingCat.of K))) [GrpObj A]

/-- Post-composition with a group isomorphism `φ` on points. -/
def postPts (φ : restrictGrpObj K 𝒜₀ ⟶ A) [IsIso φ] [IsMonHom φ] {T : Type u} [CommRing T]
    (ψ : K →+* T) : PtsAt (restrictGrpObj K 𝒜₀) ψ ≃* PtsAt A ψ where
  toFun x := x ≫ φ
  invFun y := y ≫ inv φ
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by
    rw [Hom.mul_def, Hom.mul_def, Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
      CartesianMonoidalCategory.lift_map]

/-- `𝒜₀(ψ ∘ R₀) ≅ A(ψ)` for `ψ : K → T`, from `φ : 𝒜₀|_K ≅ A` and the base change adjunction. -/
def modelPts0 (φ : restrictGrpObj K 𝒜₀ ⟶ A) [IsIso φ] [IsMonHom φ] {T : Type u} [CommRing T]
    (ψ : K →+* T) : PtsAt 𝒜₀ (ψ.comp (algebraMap R₀ K)) ≃* PtsAt A ψ :=
  (restrictPts' 𝒜₀ ψ (ψ.comp (algebraMap R₀ K)) rfl).symm.trans (postPts 𝒜₀ A φ ψ)

theorem modelPts0_map (φ : restrictGrpObj K 𝒜₀ ⟶ A) [IsIso φ] [IsMonHom φ] {T T' : Type u}
    [CommRing T] [CommRing T'] (ψ : K →+* T) (ρ : T →+* T')
    (ψ' : K →+* T') (h : ρ.comp ψ = ψ') (x : PtsAt 𝒜₀ (ψ.comp (algebraMap R₀ K))) :
    modelPts0 𝒜₀ A φ ψ' (PtsAt.map 𝒜₀ ρ (by rw [← h, RingHom.comp_assoc]) x) =
      PtsAt.map A ρ h (modelPts0 𝒜₀ A φ ψ x) := by
  have h1 : (restrictPts' 𝒜₀ ψ' (ψ'.comp (algebraMap R₀ K)) rfl).symm
      (PtsAt.map 𝒜₀ ρ (by rw [← h, RingHom.comp_assoc]) x) =
      PtsAt.map (restrictGrpObj K 𝒜₀) ρ h ((restrictPts' 𝒜₀ ψ (ψ.comp (algebraMap R₀ K)) rfl).symm x) := by
    apply (restrictPts' 𝒜₀ ψ' (ψ'.comp (algebraMap R₀ K)) rfl).injective
    rw [MulEquiv.apply_symm_apply,
      restrictPts'_map 𝒜₀ rfl rfl ρ h (by rw [← h, RingHom.comp_assoc]),
      MulEquiv.apply_symm_apply]
  simp only [modelPts0, MulEquiv.trans_apply]
  rw [h1]
  simp only [postPts, MulEquiv.coe_mk, Equiv.coe_fn_mk, PtsAt.map, MonoidHom.coe_mk,
    OneHom.coe_mk, Category.assoc]

end Model

end KLOS.Descent.E123

end
