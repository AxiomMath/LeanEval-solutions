module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPrimeHeckeCuspidal
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPrimeHeckeCommutation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalNormalizedHecke
open CompactQuotientL2 CuspidalZeroModeClosed
variable {q : ℕ} [NeZero q]

/-- Actual unramified prime indices at the original level. -/
def Prime (q : ℕ) := {p : ℕ // p.Prime ∧ p.Coprime q}

instance prime_fact (p : Prime q) : Fact p.val.Prime := ⟨p.property.1⟩

/-- The actual chi(p)-normalized prime Hecke restriction on the original cuspidal Hilbert space. -/
def operator (χ : DirichletCharacter ℂ q) (p : Prime q) : closedSubmodule χ →L[ℂ] closedSubmodule χ :=
  χ (p.val : ZMod q) • OriginalPrimeHeckeCuspidal.operator p.val p.property.2 χ

/-- Character normalization and original quotient operator values are retained literally. -/
theorem operator_val (χ : DirichletCharacter ℂ q) (p : Prime q) (f : closedSubmodule χ) :
    (operator χ p f).val = OriginalPrimeHecke.twisted p.val p.property.2 χ f.val := rfl

/-- The genuine normalized cusp restriction is symmetric. -/
theorem symmetric (χ : DirichletCharacter ℂ q) (p : Prime q) : (operator χ p).toLinearMap.IsSymmetric := by
  intro f g
  exact PrimeHeckeSymmetry.operator_symmetric p.val p.property.2 χ f.val g.val

/-- The actual normalized original prime Hecke family commutes on the original cusp space. -/
theorem commute (χ : DirichletCharacter ℂ q) (p l : Prime q) : Commute (operator χ p) (operator χ l) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  change (operator χ p (operator χ l f)).val = (operator χ l (operator χ p f)).val
  simp only [operator_val]
  exact congrArg (fun T : DomainL2 q →L[ℂ] DomainL2 q => T f.val)
    (OriginalPrimeHeckeCommutation.twisted_commute p.val l.val p.property.2 l.property.2 χ).eq

/-- Actual self-adjointness, with no spectral or invariance assumption. -/
theorem selfAdjoint (χ : DirichletCharacter ℂ q) (p : Prime q) : IsSelfAdjoint (operator χ p) :=
  (symmetric χ p).isSelfAdjoint

end DirichletWeylBound.OriginalNormalizedHecke
