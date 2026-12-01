module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFiniteHeckeBasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPrimeHeckeLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalNormalizedHeckeResolvent
open OriginalNormalizedHecke OriginalCuspidalEigenspace OriginalFiniteHeckeBasis
open CuspidalZeroModeClosed CompactQuotientL2 EffectiveNebentypus
variable {q : ℕ} [NeZero q]

/-- The previously named obligation follows from actual full original Hecke/R1 commutation. -/
theorem commutes (χ : DirichletCharacter ℂ q) : ResolventCommutes χ := by
  intro p
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  change AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ)
      (χ (p.val : ZMod q) • PrimeHeckeL2.operator p.val p.property.2 χ f.val) =
    χ (p.val : ZMod q) • PrimeHeckeL2.operator p.val p.property.2 χ
      (AutomorphicLaplacian.baseResolvent (character χ) (norm_character χ) f.val)
  rw [map_smul]
  exact congrArg (fun x : DomainL2 q => χ (p.val : ZMod q) • x)
    (OriginalPrimeHeckeLaplacian.resolvent_commute p.val p.property.2 χ 1 zero_lt_one f.val).symm

end DirichletWeylBound.OriginalNormalizedHeckeResolvent
