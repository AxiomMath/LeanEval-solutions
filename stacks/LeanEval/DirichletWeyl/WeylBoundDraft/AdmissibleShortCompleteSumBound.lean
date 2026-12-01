module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortDyadicPoisson
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortCompleteSumBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortCompleteSumBound
open Complex AdmissibleShortDyadicPoisson
open scoped FourierTransform

lemma norm_term_le {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (T Δ d : ℝ) (n : DyadicSeries.Scale) (b : Bool) (m : HOctantPoisson.Frequency) :
    ‖term (r := r) χ T Δ d n b m‖ ≤
      ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d ((q*r : ℕ) : ℝ) n b)
        (MultidimensionalPoisson.latticePoint 3 (((q*r : ℕ) : ℝ)⁻¹) m)‖ := by
  have hc : (0:ℝ) < (q*r : ℕ) := by exact_mod_cast NeZero.pos (q*r)
  rw [term,norm_div,norm_mul,Complex.norm_natCast]
  apply (div_le_iff₀ hc).mpr
  exact (mul_le_mul_of_nonneg_right (ShortCompleteSumBound.norm_dualCoefficient_le χ b m) (norm_nonneg _)).trans_eq (mul_comm _ _)

end DirichletWeylBound.AdmissibleShortCompleteSumBound
