module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CutoffEisenstein
public import LeanEval.DirichletWeyl.WeylBoundDraft.CutoffLogProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CutoffPoincarePairing
open Complex MeasureTheory Set PoincareUnfolding PoincareDomainL2 PositiveHeightCutoff
open scoped ComplexConjugate
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- The actual original inner product against a compact-height Eisenstein approximation unfolds on the fixed compact Poincare seed. -/
theorem inner_eq_seed_pair (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) (N : ℕ) (s : ℂ) :
    inner ℂ (value χ n φ hφ ha hs)
      (value χ 0 (power N s) (continuous_power N s)
        (one_div_pos.mpr (radius_pos N)) (support_power N s)) =
      ∫ z in cuspStrip, conj (PoincareSeries.seed n φ z)*CutoffEisenstein.value χ N s z := by
  have hi := seedPair_integrable_cuspStrip n φ (CutoffEisenstein.value χ N s)
    hφ (CutoffEisenstein.continuous_value χ N s) ha hs
  have he := congrArg conj (poincare_unfold_cuspStrip χ n φ (CutoffEisenstein.value χ N s)
    (CutoffEisenstein.value_automorphic χ N s) hi)
  rw [← integral_conj,← integral_conj] at he
  simp only [map_mul,starRingEnd_self_apply,seedPair] at he
  rw [L2.inner_def]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [PoincareDomainL2.value_ae χ n φ hφ ha hs,
    PoincareDomainL2.value_ae χ 0 (power N s) (continuous_power N s)
      (one_div_pos.mpr (radius_pos N)) (support_power N s)] with z hf he
  rw [RCLike.inner_apply,hf,he]
  exact mul_comm _ _

end DirichletWeylBound.CutoffPoincarePairing
