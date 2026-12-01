module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJModel

set_option maxSynthPendingDepth 3

/-!
# G3 glue, leaf SP

`spec_of_generic_of_ajFam` (the statement of `spec_of_generic` in `GlueB2fg`) is a corollary of the
field `ModelAJ.aj_fam`; the only work is matching `fibreMap` with `ringFibreMap`.
See `blueprint/B-LNT-G3-glueSP.md`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  Polynomial Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.R2

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {f : k[X]}

theorem mem_picDegZero_of_famDegZero' (c : Chart (j ≫ P1.toSpec k) f) (π : T ⟶ U) {S : Type u}
    [CommRing S] (ψ : Localization.Away f →+* S) {x : (relFibre c π ψ).picardGroup}
    (hx : x ∈ famDegZero c π ψ) {L : Type u} [Field L] (θ : S →+* L) :
    pullbackPicardHom (fibreMap c π ψ θ) x ∈ picDegZero (relπ c π (θ.comp ψ)) := by
  simp only [famDegZero, AddSubgroup.mem_iInf, AddSubgroup.mem_comap] at hx
  exact hx L _ θ

end KLOS.Descent

namespace KLOS.Descent

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {f : k[X]}

theorem essFT_of_comp_SP {A K L : Type u} [CommRing A] [CommRing K] [CommRing L] (ψ : A →+* K)
    (φ : K →+* L) (h : EssFT (φ.comp ψ)) : EssFT φ := by
  letI := ψ.toAlgebra
  letI := φ.toAlgebra
  letI := (φ.comp ψ).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.EssFiniteType A L := h
  exact Algebra.EssFiniteType.of_comp A K L

/-- **Leaf (regularity).**  A smooth algebra over a field is a regular ring (Stacks 00TT / 0568 + Noetherian).
Not in Mathlib at the pinned revision; statement only. -/
theorem isRegularRing_of_smooth_field (K : Type u) [Field K] (S : Type u) [CommRing S] [Algebra K S]
    [Algebra.Smooth K S] : IsRegularRing S :=
  haveI : Algebra.FiniteType K S := inferInstance
  Stacks.Smooth.RegularRingAscent.isRegularRing_of_formallySmooth K S

theorem ringFibreMap_eq_fibreMap (c : Chart (j ≫ P1.toSpec k) f) (π : T ⟶ U) {S : Type u}
    [CommRing S] (ψ : Localization.Away f →+* S) {L : Type u} [Field L] (θ : S →+* L) :
    ringFibreMap c π ψ θ = fibreMap c π ψ θ := by
  unfold ringFibreMap fibreMap pullback.map
  apply pullback.hom_ext <;> simp

/-- **Leaf SP (specialisation).**  Corollary of the field `ModelAJ.aj_fam`; this is the statement of
`spec_of_generic` in `GlueB2fg.lean` with the extra hypotheses `IsRegularRing S` and `EssFT psiS`. -/
theorem spec_of_generic_of_ajFam [CharZero k] {π : T ⟶ U} (c : Chart (j ≫ P1.toSpec k) f)
    [IsDomain (Localization.Away f)] {J : Over (Spec (CommRingCat.of (Localization.Away f)))}
    [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J] (M : ModelAJ c π J)
    (k₁ : Type u) [Field k₁] [Algebra k k₁] [Algebra.EssFiniteType k k₁]
    (Rr : Type u) [CommRing Rr] [Algebra k₁ Rr] [IsDomain Rr] [Algebra.Smooth k₁ Rr]
    [IsDomain (testRing (f := f) k₁ Rr)] [IsRegularRing (testRing (f := f) k₁ Rr)]
    (hψe : EssFT (psiS (f := f) k₁ Rr))
    (𝓛 : (famScheme (j := j) k₁ Rr π).picardGroup)
    (hdeg : pullbackPicardHom (famMap (π := π) c k₁ Rr) 𝓛 ∈ famDegZero c π (psiS (f := f) k₁ Rr))
    (s : PtsAt J (psiS (f := f) k₁ Rr))
    (hgen : ∀ (hθ : EssFT ((algebraMap (testRing (f := f) k₁ Rr)
        (FractionRing (testRing (f := f) k₁ Rr))).comp (psiS (f := f) k₁ Rr))),
      PtsAt.map J (algebraMap _ (FractionRing (testRing (f := f) k₁ Rr))) rfl s =
        M.aj _ hθ (Multiplicative.ofAdd
          ⟨pullbackPicardHom (fibreMap c π (psiS (f := f) k₁ Rr)
              (algebraMap _ (FractionRing (testRing (f := f) k₁ Rr))))
              (pullbackPicardHom (famMap (π := π) c k₁ Rr) 𝓛),
            mem_picDegZero_of_famDegZero' c π _ hdeg _⟩))
    {L : Type u} [Field L] (θ : testRing (f := f) k₁ Rr →+* L)
    (hθ : EssFT (θ.comp (psiS (f := f) k₁ Rr))) :
    PtsAt.map J θ rfl s =
      M.aj (θ.comp (psiS (f := f) k₁ Rr)) hθ (Multiplicative.ofAdd
        ⟨pullbackPicardHom (fibreMap c π (psiS (f := f) k₁ Rr) θ)
            (pullbackPicardHom (famMap (π := π) c k₁ Rr) 𝓛),
          mem_picDegZero_of_famDegZero' c π _ hdeg θ⟩) :=
  M.aj_fam (psiS (f := f) k₁ Rr) hψe _
    (fun {L} _ θ' => by
      rw [ringFibreMap_eq_fibreMap]
      exact mem_picDegZero_of_famDegZero' c π _ hdeg θ') s (hgen _) θ (essFT_of_comp_SP _ _ hθ)

end KLOS.Descent

end
