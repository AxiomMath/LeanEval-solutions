module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny

set_option maxSynthPendingDepth 3

/-!
# Weil's theorem, algebraic core

Given a *generic point datum* `D` of an abelian variety `J` over `K` (a field `L₀ ⊇ K` and a point
`ξ ∈ J(L₀)` such that every `L`-point `x` of `J` has a "generic translate": there are a field `M`
over `L` and two `L₀`-embeddings into `M` with `x · ξ_M = ξ'_M`), and a natural family of group
isomorphisms `θ_L : J(L) ≃ J'(L)` together with a morphism `Θ₀ : J → J'` extending `θ(ξ)`, we show
that `θ` is induced by a *homomorphism* `H : J → J'` (rigidity).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)
open CartesianMonoidalCategory

universe u

namespace KLOS.Neron.Spec

section Basic

variable {K : Type u} [Field K]

/-- Postcomposition with a homomorphism preserves the product of morphisms. -/
theorem comp_mul_of_isMonHom {X J J' : Over (Spec (CommRingCat.of K))} [GrpObj J] [GrpObj J']
    (H : J ⟶ J') [IsMonHom H] (a b : X ⟶ J) : (a * b) ≫ H = (a ≫ H) * (b ≫ H) := by
  simp only [Hom.mul_def, Category.assoc]
  rw [IsMonHom.mul_hom, ← Category.assoc, CartesianMonoidalCategory.lift_map]

/-- `PtsAt.map` along a ring map of fields is injective. -/
theorem ptsAt_map_injective {J : Over (Spec (CommRingCat.of K))} [GrpObj J]
    {L M : Type u} [Field L] [Field M] (ρ : L →+* M) {φ : K →+* L} {φ' : K →+* M}
    (h : ρ.comp φ = φ') : Function.Injective (PtsAt.map J ρ h) := by
  intro a b hab
  have hf : Flat (Spec.map (CommRingCat.ofHom ρ)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    letI : Algebra L M := ρ.toAlgebra
    exact (inferInstance : Module.Flat L M)
  have hs : Surjective (Spec.map (CommRingCat.ofHom ρ)) :=
    ⟨fun y => ⟨(default : Spec (.of M)), Subsingleton.elim _ _⟩⟩
  haveI := Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom ρ))
  have := congrArg Over.Hom.left hab
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom,
    Over.homMk_left] at this
  exact Over.OverMorphism.ext ((cancel_epi (Spec.map (CommRingCat.ofHom ρ))).1 this)

end Basic

section Core

variable {K : Type u} [Field K]

/-- A *generic point datum* for `J`: a field `L₀` over `K`, a point `ξ ∈ J(L₀)` such that every
point `x ∈ J(L)` has a generic translate `x · ξ_M = ξ'_M` over a field `M ⊇ L` with
`L₀`-structures `ρ₀, ρ₀'`. -/
structure GenericData (J : Over (Spec (CommRingCat.of K))) [GrpObj J] where
  L0 : Type u
  [field : Field L0]
  φ0 : K →+* L0
  ξ : PtsAt J φ0
  spread : ∀ {L : Type u} [Field L] (φ : K →+* L) (x : PtsAt J φ),
    ∃ (M : Type u) (_ : Field M) (ρ : L →+* M) (ρ0 ρ0' : L0 →+* M)
      (h0 : ρ0.comp φ0 = ρ.comp φ) (h0' : ρ0'.comp φ0 = ρ.comp φ),
      PtsAt.map J ρ rfl x * PtsAt.map J ρ0 h0 ξ = PtsAt.map J ρ0' h0' ξ

attribute [instance] GenericData.field

variable {J J' : Over (Spec (CommRingCat.of K))} [GrpObj J] [GrpObj J'] [IsCommMonObj J]
  [IsCommMonObj J'] [IsAbelianVariety K J] [IsAbelianVariety K J']

/-- **Algebraic core of Weil's theorem.**  If `Θ₀ : J → J'` agrees with `θ` on a generic point,
then `θ` is induced by a homomorphism `H = Θ₀ · Θ₀(0)⁻¹`. -/
theorem exists_hom_of_generic (D : GenericData J)
    (θ : ∀ {L : Type u} [Field L] (φ : K →+* L), PtsAt J φ ≃* PtsAt J' φ)
    (hθ : ∀ {L L' : Type u} [Field L] [Field L'] (ρ : L →+* L') (φ : K →+* L) (φ' : K →+* L')
      (h : ρ.comp φ = φ') (w : PtsAt J φ),
      θ φ' (PtsAt.map J ρ h w) = PtsAt.map J' ρ h (θ φ w))
    (Θ0 : J ⟶ J') (hΘ0 : D.ξ ≫ Θ0 = θ D.φ0 D.ξ) :
    ∃ H : J ⟶ J', IsMonHom H ∧
      ∀ {L : Type u} [Field L] (φ : K →+* L) (x : PtsAt J φ), θ φ x = x ≫ H := by
  let c0 : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ J' := η[J] ≫ Θ0
  let H : J ⟶ J' := Θ0 * (toUnit J ≫ c0)⁻¹
  have hH : ∀ {X : Over (Spec (CommRingCat.of K))} (z : X ⟶ J),
      z ≫ H = (z ≫ Θ0) * (toUnit X ≫ c0)⁻¹ := by
    intro X z
    simp only [H]
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc z (toUnit J), comp_toUnit]
  have hU : toUnit (𝟙_ (Over (Spec (CommRingCat.of K)))) = 𝟙 _ := toUnit_unique _ _
  have h1 : η[J] ≫ H = η[J'] := by
    rw [hH, hU, Category.id_comp]
    show c0 * c0⁻¹ = η[J']
    rw [mul_inv_cancel]
    have hone : (toUnit (𝟙_ (Over (Spec (CommRingCat.of K)))) ≫ η[J'] : 𝟙_ _ ⟶ J') = 1 :=
      (CategoryTheory.Hom.one_def).symm
    rw [hU, Category.id_comp] at hone
    exact hone.symm
  haveI hHm : IsMonHom H := KLOS.AV.isMonHom_of_unit_comp H h1
  refine ⟨H, hHm, ?_⟩
  intro L _ φ x
  obtain ⟨M, _, ρ, ρ0, ρ0', h0, h0', hprod⟩ := D.spread φ x
  apply ptsAt_map_injective ρ (rfl : ρ.comp φ = ρ.comp φ)
  rw [← hθ ρ φ _ rfl x]
  have key : ∀ (ρ' : D.L0 →+* M) (h : ρ'.comp D.φ0 = ρ.comp φ),
      θ (ρ.comp φ) (PtsAt.map J ρ' h D.ξ) = PtsAt.map J ρ' h D.ξ ≫ Θ0 := by
    intro ρ' h
    rw [hθ ρ' D.φ0 (ρ.comp φ) h, ← hΘ0]
    simp [PtsAt.map]
  have hK0 := key ρ0 h0
  have hK1 := key ρ0' h0'
  generalize PtsAt.map J ρ0 h0 D.ξ = ξM at hprod hK0
  generalize PtsAt.map J ρ0' h0' D.ξ = P at hprod hK1
  have hR : PtsAt.map J' ρ rfl (x ≫ H) = PtsAt.map J ρ rfl x ≫ H := by simp [PtsAt.map]
  rw [hR]
  generalize PtsAt.map J ρ rfl x = xM at hprod ⊢
  have e1 : θ (ρ.comp φ) xM * (ξM ≫ Θ0) = P ≫ Θ0 := by
    rw [← hK0, ← hK1, ← hprod, map_mul]
  have e2 : (P ≫ Θ0) * (toUnit _ ≫ c0)⁻¹ = (xM ≫ Θ0 * (toUnit _ ≫ c0)⁻¹) * (ξM ≫ Θ0 * (toUnit _ ≫ c0)⁻¹) := by
    have := comp_mul_of_isMonHom H xM ξM
    rw [hprod, hH, hH, hH] at this
    exact this
  rw [← e1] at e2
  have e3 : θ (ρ.comp φ) xM * (ξM ≫ Θ0) = ((xM ≫ Θ0) * (toUnit _ ≫ c0)⁻¹) * (ξM ≫ Θ0) := by
    refine mul_right_cancel (b := (toUnit _ ≫ c0)⁻¹) ?_
    rw [e2]
    exact (mul_assoc _ _ _).symm
  have e4 := mul_right_cancel e3
  rw [e4, hH]

end Core

end KLOS.Neron.Spec

end
