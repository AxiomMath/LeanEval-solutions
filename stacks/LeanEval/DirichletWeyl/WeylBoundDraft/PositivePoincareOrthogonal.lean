module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePoincareLinear
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PositivePoincareOrthogonal
open Complex MeasureTheory CompactQuotientL2 PositiveComplexL2Tests PositivePoincareLinear
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

/-- Exact original unfolding shows orthogonality when the actual infinity zero mode vanishes. -/
lemma inner_eq_zero_of_mode (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (hF : CuspFourierMode.mode χ F 1 0 =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] 0) (f : space) :
    inner ℂ F (normalized χ f) = 0 := by
  change inner ℂ F (PoincareDomainL2.value χ 0 (heightMul f).val
    (continuous _) (lower_pos _) (support_bounds _)) = 0
  rw [OriginalPoincareCoefficient.inner_eq_mode]
  apply integral_eq_zero_of_ae
  filter_upwards [hF] with y hy
  simp only [hy,Pi.zero_apply,map_zero,mul_zero]

end DirichletWeylBound.PositivePoincareOrthogonal
