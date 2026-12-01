module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareSectionPoints.Assemble
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.PoincareSectionPoints.Galois

set_option maxSynthPendingDepth 3

/-!
# Quasi-sections on rational points

For a surjective homomorphism `f : J ⟶ B` of abelian varieties over a field `L` of characteristic
`0` (not necessarily algebraically closed) there is `m > 0` with `m · B(L) ⊆ f(J(L))`.

Proof: over `L̄` the Poincaré quasi-section `g : B_L̄ ⟶ J_L̄`, `g ≫ f = [n]`, exists
(`exists_quasi_section`); `g` is spread out to a finite Galois `N/L` on rational points
(`exists_galois_points`), and `∏_{σ ∈ Gal(N/L)} σ(g(b))` is Galois invariant, hence a point of
`J(L)` (`exists_pts_of_galois`), with `f` of it equal to `b ^ (n |Gal(N/L)|)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  KLOS.Neron.Spec KLOS.Descent

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- **Quasi-sections on rational points.** For a surjective homomorphism `f : J ⟶ B` of abelian
varieties over a field of characteristic `0`, some positive multiple of every rational point of `B`
lifts to a rational point of `J`: `b ^ m = f(j)` with `m` independent of `b`. -/
theorem exists_quasi_section_points [CharZero L] {J B : Ob L} [GrpObj J] [GrpObj B]
    [IsAbelianVariety L J] [IsAbelianVariety L B] (f : J ⟶ B) [IsMonHom f]
    (hs : Function.Surjective f.left) :
    ∃ m : ℕ, 0 < m ∧ ∀ b : PtsAt B (RingHom.id L), ∃ j : PtsAt J (RingHom.id L), j ≫ f = b ^ m := by
  haveI : IsProper J.hom := (inferInstance : IsAbelianVariety L J).toIsProperVariety.toIsProper
  haveI : GeometricallyIntegral J.hom :=
    (inferInstance : IsAbelianVariety L J).toGeometricallyIntegral
  haveI : IsCommMonObj J := isCommMonObj_of_isProper_of_geometricallyIntegral J
  haveI : IsProper B.hom := (inferInstance : IsAbelianVariety L B).toIsProperVariety.toIsProper
  haveI : GeometricallyIntegral B.hom :=
    (inferInstance : IsAbelianVariety L B).toGeometricallyIntegral
  haveI : IsCommMonObj B := isCommMonObj_of_isProper_of_geometricallyIntegral B
  haveI : LocallyOfFinitePresentation J.hom := inferInstance
  haveI : CompactSpace B.left := inferInstance
  let K := AlgebraicClosure L
  haveI : IsAbelianVariety K (baseChangeOver (algebraMap L K) J) :=
    isAbelianVariety_pullbackObj J
  haveI : IsAbelianVariety K (baseChangeOver (algebraMap L K) B) :=
    isAbelianVariety_pullbackObj B
  haveI := PSP.isMonHom_bc (K := K) f
  obtain ⟨g, -, n, hn, hgf⟩ := exists_quasi_section
    (J := baseChangeOver (algebraMap L K) J) (B := baseChangeOver (algebraMap L K) B)
    ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap L K)))).map f)
    (PSP.surjective_bc f hs)
  obtain ⟨N, hfd, hgal, hN⟩ := PSP.exists_galois_points (J := J) (B := B) (K := K) g
  refine ⟨n * Nat.card (N ≃ₐ[L] N), Nat.mul_pos hn Nat.card_pos, fun b => ?_⟩
  obtain ⟨x, hx⟩ := hN b
  have hB : N.val.toRingHom.comp (algebraMap L N) = (RingHom.id K).comp (algebraMap L K) :=
    RingHom.ext fun a => N.val.commutes a
  have key : x ≫ f = PtsAt.map B (algebraMap L N) (RingHom.comp_id _) b ^ n := by
    apply ptsAt_map_injective N.val.toRingHom hB
    have hcomp : ∀ y : PtsAt J (algebraMap L N),
        PtsAt.map B N.val.toRingHom hB (y ≫ f) = PtsAt.map J N.val.toRingHom hB y ≫ f := by
      intro y
      simp [PtsAt.map, Category.assoc]
    have hb : PtsAt.map B N.val.toRingHom hB (PtsAt.map B (algebraMap L N) (RingHom.comp_id _) b) =
        PtsAt.map B (algebraMap L K) (RingHom.ext fun a => rfl : (algebraMap L K).comp (RingHom.id L) =
            (RingHom.id K).comp (algebraMap L K)) b :=
      PSP.map_map' B (algebraMap L N) N.val.toRingHom (algebraMap L K) _ hB _
        (RingHom.ext fun a => N.val.commutes a) b
    rw [hcomp, hx, PSP.Gg_comp f g n hgf, map_pow, hb]
  exact PSP.exists_pts_of_galois f n b x key

/-- The same statement for sections `J(L) = Hom(𝟙_, J)`. -/
theorem exists_quasi_section_sections [CharZero L] {J B : Ob L} [GrpObj J] [GrpObj B]
    [IsAbelianVariety L J] [IsAbelianVariety L B] (f : J ⟶ B) [IsMonHom f]
    (hs : Function.Surjective f.left) :
    ∃ m : ℕ, 0 < m ∧ ∀ b : Sections (A := L) B, ∃ j : Sections (A := L) J, j ≫ f = b ^ m := by
  obtain ⟨m, hm, H⟩ := exists_quasi_section_points f hs
  refine ⟨m, hm, fun b => ?_⟩
  obtain ⟨j, hj⟩ := H (PSP.unitIso.inv ≫ b)
  refine ⟨PSP.unitIso.hom ≫ j, ?_⟩
  have := PSP.comp_pow_of_iso (PSP.unitIso (L := L)) (PSP.unitIso.inv ≫ b) m
  rw [Iso.hom_inv_id_assoc] at this
  rw [Category.assoc, hj, this]

end KLOS.AV

end
