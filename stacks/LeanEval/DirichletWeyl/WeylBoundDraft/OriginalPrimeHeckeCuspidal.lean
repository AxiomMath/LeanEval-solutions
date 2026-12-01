module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeCuspMeans
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPrimeHecke

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPrimeHeckeCuspidal
open MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspidalZeroModeClosed
variable (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hpq : p.Coprime q)

/-- Genuine original prime Hecke cusp preservation, derived from actual branch means. -/
theorem preserves (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (hf : f ∈ closedSubmodule χ) : PrimeHeckeL2.operator p hpq χ f ∈ closedSubmodule χ := by
  apply (mem_closed_iff χ _).mpr
  apply (aeZeroMode_congr χ (measurable_representative χ _)
    (PrimeHeckeSection.measurable_transformed p χ f)
    (OriginalPrimeHecke.representative_operator p hpq χ f)).mpr
  exact PrimeHeckeCuspMeans.aeZeroMode p hpq χ f hf

/-- The actual Hecke operator restricted to the original closed cuspidal Hilbert subspace. -/
def operator (χ : DirichletCharacter ℂ q) : closedSubmodule χ →L[ℂ] closedSubmodule χ :=
  (PrimeHeckeL2.operator p hpq χ).restrict (preserves p hpq χ)

/-- Restriction retains exactly the original quotient-L2 values. -/
theorem operator_val (χ : DirichletCharacter ℂ q) (f : closedSubmodule χ) :
    (operator p hpq χ f).val = PrimeHeckeL2.operator p hpq χ f.val := rfl

/-- The cuspidal restriction inherits the norm bound of the genuine original Hecke operator. -/
theorem norm_operator_le (χ : DirichletCharacter ℂ q) :
    ‖operator p hpq χ‖ ≤ PrimeHeckeL2.bound p q := by
  apply le_trans _ (PrimeHeckeL2.norm_operator_le p hpq χ)
  apply (operator p hpq χ).opNorm_le_bound (norm_nonneg _)
  intro f
  exact (PrimeHeckeL2.operator p hpq χ).le_opNorm f.val

/-- The restricted operator retains the globally AE literal finite Hecke formula. -/
theorem representative_operator (χ : DirichletCharacter ℂ q) (f : closedSubmodule χ) :
    representative χ (operator p hpq χ f).val =ᵐ[volume] PrimeHeckeSection.transformed p χ f.val :=
  OriginalPrimeHecke.representative_operator p hpq χ f.val

end DirichletWeylBound.OriginalPrimeHeckeCuspidal
