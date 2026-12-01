module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

set_option maxSynthPendingDepth 3

/-!
# Finite affine charts of a quasi-compact `L`-scheme, covering all rational points
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron.Spec

universe u

namespace KLOS.AV.PSP

variable {L : Type u} [Field L]

/-- **Finite affine charts**: a quasi-compact `L`-scheme `B` has finitely many affine charts
`Spec R_i ⟶ B` (as `R_i`-points of `B`) such that every rational point is the specialization of the
chart point at some `L`-point of `R_i`. -/
theorem exists_charts (B : Over (Spec (.of L))) [GrpObj B] [CompactSpace B.left] :
    ∃ (ι : Type u) (_ : Finite ι) (R : ι → Type u) (_ : ∀ i, CommRing (R i))
      (_ : ∀ i, Algebra L (R i)) (p : ∀ i, PtsAt B (algebraMap L (R i))),
      ∀ b : PtsAt B (RingHom.id L), ∃ (i : ι) (β : R i →ₐ[L] L),
        PtsAt.map B β.toRingHom (RingHom.ext fun a => β.commutes a) (p i) = b := by
  set 𝒰 := B.left.affineCover.finiteSubcover with h𝒰
  let R : 𝒰.I₀ → CommRingCat.{u} := fun j => Γ(𝒰.X j, ⊤)
  let c : ∀ j, Spec (R j) ⟶ B.left := fun j => (𝒰.X j).isoSpec.inv ≫ 𝒰.f j
  have hc : ∀ j, IsOpenImmersion (c j) := fun j => by
    haveI := (inferInstance : IsOpenImmersion (𝒰.f j)); dsimp only [c]; infer_instance
  let φ : ∀ j, CommRingCat.of L ⟶ R j := fun j => Spec.preimage (c j ≫ B.hom)
  have hφ : ∀ j, Spec.map (φ j) = c j ≫ B.hom := fun j => Spec.map_preimage _
  letI : ∀ j, Algebra L (R j) := fun j => (φ j).hom.toAlgebra
  refine ⟨𝒰.I₀, inferInstance, fun j => R j, fun j => inferInstance, fun j => inferInstance,
    fun j => Over.homMk (c j) (by simp only [Over.mk_hom]; exact (hφ j).symm), ?_⟩
  intro b
  obtain ⟨j, x, hx⟩ := 𝒰.exists_eq (b.left (IsLocalRing.closedPoint L))
  have hrange : Set.range b.left ⊆ Set.range (c j) := by
    rintro _ ⟨y, rfl⟩
    have : y = IsLocalRing.closedPoint L :=
      @Subsingleton.elim (Spec (CommRingCat.of L)) _ y _
    subst this
    rw [← hx]
    exact ⟨(𝒰.X j).isoSpec.hom x, by simp [c]⟩
  haveI := hc j
  set m : Spec (CommRingCat.of L) ⟶ Spec (R j) := IsOpenImmersion.lift (c j) b.left hrange with hm
  have hm' : m ≫ c j = b.left := IsOpenImmersion.lift_fac _ _ _
  set β0 : R j ⟶ CommRingCat.of L := Spec.preimage m with hβ0
  have hβ0' : Spec.map β0 = m := Spec.map_preimage _
  have hcomp : φ j ≫ β0 = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hβ0', hφ j, ← Category.assoc, hm', Over.w b]
    simp
  let β : R j →ₐ[L] L :=
    { β0.hom with
      commutes' := fun l => by
        have := congrArg (fun f => f.hom l) hcomp
        exact this }
  refine ⟨j, β, ?_⟩
  apply Over.OverMorphism.ext
  simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Over.comp_left, ptsHom, Over.homMk_left]
  show Spec.map β0 ≫ c j = b.left
  rw [hβ0', hm']

end KLOS.AV.PSP

end
