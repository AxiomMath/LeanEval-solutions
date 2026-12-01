module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Criterion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.LangNeronBase
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Main

set_option maxSynthPendingDepth 3

/-!
# Lang–Néron from a Picard-group embedding

Finite generation of the group of sections `J(Spec k[X]_f)` of an abelian scheme `J`,
deduced from an embedding of a finitely generated Picard-type subgroup (`HasPicEmbedding`)
together with the Mordell–Weil theorem over a finitely generated field. Final step of the
Lang–Néron descent, see BLUEPRINT-LangNeron.md.

## Main results
* `KLOS.Neron.Spec.fg_sections_of_picEmbedding` : under `HasPicEmbedding`, `Sections J` is a
  finitely generated group.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Polynomial

universe u
namespace KLOS.Neron.Spec

variable {A : Type u} [CommRing A] {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- **Lang–Néron for `J`, from the comparison with Picard groups** (`HasPicEmbedding`). -/
theorem fg_sections_of_picEmbedding [CharZero k] (hk : Algebra.EssFiniteType ℚ k)
    (h : Setting k U T j π) {f : k[X]} (hf : f ≠ 0) (c : Chart (j ≫ P1.toSpec k) f)
    (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J] (P0 : AddSubgroup T.picardGroup) (Φ : Multiplicative P0 →* Sections J)
    (hemb : HasPicEmbedding c π J P0 Φ) : Group.FG (Sections J) := by
  obtain ⟨L, hLf, φ, hfin, -, ι, hι, -⟩ := hemb
  haveI : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  letI : Algebra (FractionRing (Localization.Away f)) L := φ.toAlgebra
  haveI : Module.Finite (FractionRing (Localization.Away f)) L := hfin
  haveI : CharZero (FractionRing (Localization.Away f)) :=
    charZero_of_injective_ringHom (f := (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f))).comp (algebraMap k (Localization.Away f)))
      (RingHom.injective _)
  haveI : CharZero L := MordellWeil.charZero_of_finite (K := FractionRing (Localization.Away f))
  have hess := MordellWeil.essFiniteType_of_finite (K := FractionRing (Localization.Away f)) (L := L)
    (by convert essFiniteType_fractionRing_away hk f <;>
      first | rfl | exact Subsingleton.elim _ _)
  set ψK : Localization.Away f →+* FractionRing (Localization.Away f) := algebraMap _ _
  have hinj : Function.Injective (ι.comp (PtsAt.ofSection J (φ.comp ψK))) := by
    have e : PtsAt.ofSection J (φ.comp ψK) = (PtsAt.map J φ (rfl : φ.comp ψK = φ.comp ψK)).comp
        (PtsAt.ofSection J ψK) := by
      ext s; simp
    rw [MonoidHom.coe_comp, e]
    refine hι.comp ?_
    exact (PtsAt.map_injective_of_field J φ ψK).comp (ofSection_injective_fractionRing J)
  obtain ⟨h1, h2, h3⟩ := baseFibre_hyps h c (φ.comp ψK)
  have hfg := MordellWeil.pic_fg_of_curve L hess _ _ h1 h2 h3
  have hfg' : AddGroup.FG (Additive (Sections J)) := by
    refine MordellWeil.fg_of_injective (G := Additive (Sections J))
      (H := Additive (Multiplicative (baseFibre c π (φ.comp ψK)).picardGroup))
      (MonoidHom.toAdditive (ι.comp (PtsAt.ofSection J (φ.comp ψK)))) hinj hfg
  exact GroupFG.iff_add_fg.mpr hfg'

end KLOS.Neron.Spec
end
