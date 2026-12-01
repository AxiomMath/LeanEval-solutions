module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeReflectionPoints
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPrimeHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalReflection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPrimeHeckeReflection
open UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode HyperbolicQuotient
open KloostermanCosets
variable (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hpq : p.Coprime q)

omit [NeZero q] in
/-- The genuine canonical quotient representative is invariant under every integer translation. -/
lemma representative_translation (χ : DirichletCharacter ℂ q) (F : DomainL2 q) (n : ℤ) (z : UpperHalfPlane) :
    representative χ F (translation n • z)=representative χ F z := by
  simpa only [gamma0Projection_smul,EffectiveNebentypus.character_projection,
    nebentypus_translation,one_mul] using!
      representative_automorphic χ F (gamma0Projection q (translationGamma0 q n)) z

/-- Genuine prime Hecke and geometric reflection commute on the full original quotient Hilbert space. -/
theorem operator_apply_commute (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    OriginalReflection.operator χ (PrimeHeckeL2.operator p hpq χ F) =
      PrimeHeckeL2.operator p hpq χ (OriginalReflection.operator χ F) := by
  have hleft := (OriginalReflection.operator_representative χ (PrimeHeckeL2.operator p hpq χ F)).trans
    ((measurePreserving_smul J volume).quasiMeasurePreserving.ae_eq_comp
      (OriginalPrimeHecke.representative_operator p hpq χ F))
  have hright := (OriginalPrimeHecke.representative_operator p hpq χ (OriginalReflection.operator χ F)).trans
    (PrimeHeckeSection.apply_ae_congr p χ (OriginalReflection.operator_representative χ F))
  have he : (fun z => PrimeHeckeAction.apply p χ (representative χ F) (J • z)) =
      PrimeHeckeAction.apply p χ (fun z => representative χ F (J • z)) := by
    funext z
    exact (PrimeHeckeReflectionPoints.apply_reflection p χ (representative χ F)
      (representative_translation χ F) z).symm
  have hae := hleft.trans ((Filter.EventuallyEq.of_eq he).trans hright.symm)
  apply Lp.ext
  exact (representative_ae_domain χ _).symm.trans
    ((hae.filter_mono (ae_mono Measure.restrict_le_self)).trans (representative_ae_domain χ _))

/-- Equality of the actual original bounded compositions, in the reflection-first orientation. -/
theorem operator_comp_commute (χ : DirichletCharacter ℂ q) :
    (OriginalReflection.operator χ).comp (PrimeHeckeL2.operator p hpq χ) =
      (PrimeHeckeL2.operator p hpq χ).comp (OriginalReflection.operator χ) := by
  apply ContinuousLinearMap.ext
  exact operator_apply_commute p hpq χ

lemma operator_commute (χ : DirichletCharacter ℂ q) :
    Commute (OriginalReflection.operator χ) (PrimeHeckeL2.operator p hpq χ) :=
  operator_comp_commute p hpq χ

/-- The actual character-normalized self-adjoint prime operator retains reflection commutation. -/
lemma twisted_commute (χ : DirichletCharacter ℂ q) :
    Commute (OriginalReflection.operator χ) (OriginalPrimeHecke.twisted p hpq χ) := by
  apply ContinuousLinearMap.ext
  intro F
  change OriginalReflection.operator χ (χ (p : ZMod q) • PrimeHeckeL2.operator p hpq χ F) =
    χ (p : ZMod q) • PrimeHeckeL2.operator p hpq χ (OriginalReflection.operator χ F)
  rw [map_smul,operator_apply_commute]

end DirichletWeylBound.OriginalPrimeHeckeReflection
