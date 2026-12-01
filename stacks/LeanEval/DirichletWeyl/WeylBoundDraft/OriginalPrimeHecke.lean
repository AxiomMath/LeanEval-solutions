module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeDistinct
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalRationalPairing

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPrimeHecke
open MeasureTheory OnePoint PrimeHeckeRepresentatives PrimeHeckeCovariance PrimeHeckeAction PrimeHeckeSection PrimeHeckeL2
open CompactQuotientL2 CuspidalZeroMode HyperbolicQuotient
open scoped Pointwise
variable (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hpq : p.Coprime q)

/-- The canonical representative of the actual bounded operator is globally the literal Hecke formula. -/
lemma representative_operator (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    representative χ (operator p hpq χ F) =ᵐ[volume] transformed p χ F := by
  apply (EquivariantDomainL2.ae_domain_iff (EffectiveNebentypus.character χ)
    (representative_automorphic χ (operator p hpq χ F))
    (transformed_automorphic p hpq χ F)).mp
  exact (representative_ae_domain χ _).trans (operator_ae p hpq χ F)

include hpq in
/-- Concrete bounded prime Hecke action on the original quotient, with no abstract Hecke assumption. -/
theorem exists_bounded_operator (χ : DirichletCharacter ℂ q) :
    ∃ T : DomainL2 q →L[ℂ] DomainL2 q, ‖T‖ ≤ bound p q ∧
      ∀ F : DomainL2 q, representative χ (T F) =ᵐ[volume]
        (fun z => (Real.sqrt p : ℂ)⁻¹*((∑ b : ZMod p,
          representative χ F (real p (b : Index p) • z))+
            (χ⁻¹ (p : ZMod q))^2*representative χ F (real p ∞ • z))) := by
  refine ⟨operator p hpq χ,norm_operator_le p hpq χ,?_⟩
  intro F
  filter_upwards [representative_operator p hpq χ F] with z hz
  simpa only [transformed,PrimeHeckeAction.apply,sum_formula] using hz

/-- Exact original inner product as a finite sum over the genuine transformed domains. -/
lemma inner_changed_domains (χ : DirichletCharacter ℂ q) (F G : DomainL2 q) :
    inner ℂ G (operator p hpq χ F)=(Real.sqrt p : ℂ)⁻¹*∑ i : Index p,
      weight p χ i*∫ z in real p i • gamma0Domain q,
        representative χ F z*star (representative χ G ((real p i)⁻¹ • z)) := by
  change inner ℂ G (value p χ F)=_
  rw [value,inner_smul_right,inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_smul_right]
  congr 1
  exact OriginalRationalPairing.inner_change_domain χ (rational p i) F G

/-- The actual character twist whose symmetry is a separate correspondence obligation. -/
def twisted (χ : DirichletCharacter ℂ q) : DomainL2 q →L[ℂ] DomainL2 q :=
  χ (p : ZMod q) • operator p hpq χ

lemma norm_twisted_le (χ : DirichletCharacter ℂ q) : ‖twisted p hpq χ‖ ≤ bound p q := by
  rw [twisted,norm_smul,PrimeHeckeAdjointAlgebra.norm_character_prime p hpq,one_mul]
  exact norm_operator_le p hpq χ

end DirichletWeylBound.OriginalPrimeHecke
