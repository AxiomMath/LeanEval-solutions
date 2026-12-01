module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeCommutation
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeSymmetry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPrimeHeckeCommutation
open MeasureTheory PrimeHeckeAction PrimeHeckeSection PrimeHeckeL2 OriginalPrimeHecke
open CompactQuotientL2 CuspidalZeroMode HyperbolicQuotient
variable (p l : ℕ) [Fact p.Prime] [Fact l.Prime] {q : ℕ} [NeZero q]
variable (hpq : p.Coprime q) (hlq : l.Coprime q)

/-- The true composed original operator has the composed literal formula globally almost everywhere. -/
lemma representative_comp (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    representative χ (operator p hpq χ (operator l hlq χ F)) =ᵐ[volume]
      PrimeHeckeAction.apply p χ (PrimeHeckeAction.apply l χ (representative χ F)) :=
  (representative_operator p hpq χ _).trans (apply_ae_congr p χ (representative_operator l hlq χ F))

/-- Pairwise commutation of the actual original operator values, including equal primes. -/
lemma operator_apply_commute (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    operator p hpq χ (operator l hlq χ F)=operator l hlq χ (operator p hpq χ F) := by
  have he := PrimeHeckeCommutation.apply_commute_automorphic p l χ (representative χ F)
    (PrimeHeckeOrbitUnfolding.representative_gamma0 χ F)
  have hae := (representative_comp p l hpq hlq χ F).trans
    ((Filter.EventuallyEq.of_eq he).trans (representative_comp l p hlq hpq χ F).symm)
  apply Lp.ext
  exact (representative_ae_domain χ _).symm.trans
    ((hae.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)).trans (representative_ae_domain χ _))

/-- Genuine pairwise commutation as continuous complex-linear maps on the original quotient. -/
lemma operator_comp_commute (χ : DirichletCharacter ℂ q) :
    (operator p hpq χ).comp (operator l hlq χ)=(operator l hlq χ).comp (operator p hpq χ) := by
  apply ContinuousLinearMap.ext
  exact operator_apply_commute p l hpq hlq χ

lemma operator_commute (χ : DirichletCharacter ℂ q) :
    Commute (operator p hpq χ) (operator l hlq χ) := operator_comp_commute p l hpq hlq χ

/-- The actual character-normalized self-adjoint prime Hecke operators commute. -/
lemma twisted_commute (χ : DirichletCharacter ℂ q) :
    Commute (twisted p hpq χ) (twisted l hlq χ) := by
  change (twisted p hpq χ).comp (twisted l hlq χ)=(twisted l hlq χ).comp (twisted p hpq χ)
  apply ContinuousLinearMap.ext
  intro F
  change χ (p : ZMod q) • operator p hpq χ (χ (l : ZMod q) • operator l hlq χ F)=
    χ (l : ZMod q) • operator l hlq χ (χ (p : ZMod q) • operator p hpq χ F)
  rw [map_smul,map_smul,smul_smul,smul_smul,operator_apply_commute p l hpq hlq χ]
  rw [mul_comm (χ (p : ZMod q))]

lemma commuting_selfAdjoint (χ : DirichletCharacter ℂ q) :
    IsSelfAdjoint (twisted p hpq χ) ∧ IsSelfAdjoint (twisted l hlq χ) ∧
      Commute (twisted p hpq χ) (twisted l hlq χ) :=
  ⟨PrimeHeckeSymmetry.twisted_selfAdjoint p hpq χ,
    PrimeHeckeSymmetry.twisted_selfAdjoint l hlq χ,twisted_commute p l hpq hlq χ⟩

end DirichletWeylBound.OriginalPrimeHeckeCommutation
