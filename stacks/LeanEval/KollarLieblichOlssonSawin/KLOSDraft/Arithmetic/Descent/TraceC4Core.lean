module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceC4Core2

set_option maxSynthPendingDepth 3

/-!
# C4, abstract scheme-theoretic cores (see `blueprint/B-descent-LNTb-curve.md`, `B-AV-c4.md`)

Proof of `generic_point_lift`: with `P = V ×ₖ B` and `Y = P ×ₖ U`, let `Z ⊆ P` be the set of `p`
such that the two sections `F, G : Y ⟶ J` agree on the whole fibre `Y_p = {p} ×ₖ U`.
* `isClosed_agree`: `Z` is closed (the equalizer is closed as `J → U` is separated and
  `Y → P` is universally open, being a base change of `U → Spec k`).
* `exists_point_of_dense`: `B` proper over `k`, `S` dense `k`-points of `V = Spec R` lying (with a
  `B`-point) in the closed `Z` ⇒ the generic `Ω`-point of `V` lifts to a point of `Z`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Descent.C4

variable {k : Type u} [Field k]

/-- **Core 1.**  The set of points `x` of `P` over which `F` and `G : P ×ₖ U ⟶ J` (two morphisms
over `U`, `J → U` separated) agree on the entire fibre is closed. -/
theorem isClosed_agree {P U J : Scheme.{u}} (p : P ⟶ Spec (.of k)) (u : U ⟶ Spec (.of k))
    (j : J ⟶ U) [IsSeparated j] (F G : pullback p u ⟶ J)
    (hF : F ≫ j = pullback.snd p u) (hG : G ≫ j = pullback.snd p u) :
    IsClosed {x : P.carrier | ∀ y : (pullback p u).carrier, (pullback.fst p u).base y = x →
      (pullback.lift F G (hF.trans hG.symm)).base y ∈ Set.range (pullback.diagonal j).base} := by
  haveI : UniversallyOpen u := inferInstance
  haveI : UniversallyOpen (pullback.fst p u) := inferInstance
  have hE : IsClosed (Set.range (pullback.diagonal j).base) :=
    (IsClosedImmersion.isClosedEmbedding (pullback.diagonal j)).isClosed_range
  have hopen : IsOpen ((pullback.lift F G (hF.trans hG.symm)).base ⁻¹'
      (Set.range (pullback.diagonal j).base)ᶜ) :=
    hE.isOpen_compl.preimage (pullback.lift F G (hF.trans hG.symm)).continuous
  have := (pullback.fst p u).isOpenMap _ hopen
  convert this.isClosed_compl using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_image, Set.mem_preimage, not_exists,
    not_and, not_not]
  exact ⟨fun h y hy hx => hy (h y hx), fun h y hx => by_contra fun hy => h y hy hx⟩

/-- **Core 2.**  `V = Spec R` (`R` a finitely generated `k`-domain), `B` proper over `k`,
`Z ⊆ V ×ₖ B` closed.  If a Zariski dense set `S` of `k`-points `ρ` of `V` each have a point of `Z`
over them, then for every algebraically closed `Ω` and injective `ω : R →ₐ[k] Ω` there is a
`k`-morphism `β : Spec Ω ⟶ B` such that the point `(Spec ω, β)` of `V ×ₖ B` lies in `Z`. -/
theorem exists_point_of_dense [IsAlgClosed k] (R : Type u) [CommRing R] [Algebra k R] [IsDomain R]
    [Algebra.FiniteType k R] (B : Scheme.{u}) (b : B ⟶ Spec (.of k)) [IsProper b]
    (Z : Set (pullback (Spec.map (CommRingCat.ofHom (algebraMap k R))) b).carrier)
    (hZ : IsClosed Z)
    (S : Set (R →ₐ[k] k)) (hS : ∀ f : R, f ≠ 0 → ∃ ρ ∈ S, ρ f ≠ 0)
    (hpt : ∀ ρ ∈ S, ∃ x ∈ Z, (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) b).base x
      = (Spec.map (CommRingCat.ofHom ρ.toRingHom)).base (default : (Spec (.of k)).carrier))
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (ω : R →ₐ[k] Ω)
    (hω : Function.Injective ω) :
    ∃ (β : Spec (.of Ω) ⟶ B)
      (h : Spec.map (CommRingCat.ofHom ω.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))
        = β ≫ b ∧ True),
      (pullback.lift (Spec.map (CommRingCat.ofHom ω.toRingHom)) β h.1).base default ∈ Z :=
  exists_point_of_dense_aux R B b Z hZ S hS hpt Ω ω hω

end KLOS.Descent.C4

end
