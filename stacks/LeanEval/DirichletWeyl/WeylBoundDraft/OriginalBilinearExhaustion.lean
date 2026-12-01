module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalBilinearInterchange
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteSpectralCutoffConsumer
public import Mathlib.Analysis.Normed.Group.Tannery

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalBilinearExhaustion
open Complex MeasureTheory Set Filter CompactQuotientL2 OriginalCubicSpectralBasis
open scoped Topology
variable {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}

/-- Every actual finite cusp truncation has the same ambient bilinear majorant. -/
lemma cusp_bound (B:Basis χ) (L:ℝ) (hL:0≤L) (F G:DomainL2 q) :
    ‖FiniteSpectralCutoffTrace.cusp B L hL F G‖≤‖F‖*‖G‖ := by
  apply (norm_sum_le _ _).trans
  exact ((OriginalEvenBilinear.summable_norm B F G).sum_le_tsum (B.evenCutoff L hL)
    (fun _ _ => norm_nonneg _)).trans (OriginalBilinearNormBounds.cusp B F G)

/-- Every actual compact selected integral has the same ambient majorant, with dt/(2pi). -/
lemma continuous_bound (hχ:χ^2≠1) (A Z:ℝ) (F G:DomainL2 q) :
    ‖FiniteSpectralCutoffTrace.continuous χ hχ A Z F G‖≤‖F‖*‖G‖ := by
  have hp : 0<2*Real.pi := by positivity
  rw [FiniteSpectralCutoffTrace.continuous,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  have hi : (∫t in Icc A Z,‖FiniteSpectralCutoffTrace.density χ hχ F G t‖)≤
      ∫t:ℝ,‖FiniteSpectralCutoffTrace.density χ hχ F G t‖ :=
    integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (fun _=>norm_nonneg _))
      (FiniteSpectralCutoffTrace.integrable_density χ hχ F G).norm
  apply (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (hi.trans (OriginalBilinearNormBounds.continuous hχ F G))) (inv_nonneg.mpr hp.le)).trans_eq
  rw [←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

lemma localized_bound (B:Basis χ) (hχ:χ^2≠1) (L:ℝ) (hL:0≤L) (A Z:ℝ) (F G:DomainL2 q) :
    ‖FiniteSpectralCutoffTrace.cusp B L hL F G+FiniteSpectralCutoffTrace.continuous χ hχ A Z F G‖≤
      2*(‖F‖*‖G‖) := by
  exact (norm_add_le _ _).trans ((add_le_add (cusp_bound B L hL F G) (continuous_bound hχ A Z F G)).trans_eq (by ring))

variable {κ:Type*} (c:κ→ℂ) (F G:κ→DomainL2 q)
    (hs:Summable (fun p=>‖c p‖*‖F p‖*‖G p‖))
include hs

lemma summable_localized (B:Basis χ) (hχ:χ^2≠1) (L:ℝ) (hL:0≤L) (A Z:ℝ) :
    Summable (fun p=>‖c p*(FiniteSpectralCutoffTrace.cusp B L hL (F p) (G p)+
      FiniteSpectralCutoffTrace.continuous χ hχ A Z (F p) (G p))‖) := by
  apply (hs.mul_left 2).of_nonneg_of_le (fun _=>norm_nonneg _)
  intro p
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (localized_bound B hχ L hL A Z (F p) (G p))
    (norm_nonneg _)).trans_eq (by ring)

/-- The genuine infinite arithmetic sum commutes with spectral exhaustion under the norm criterion. -/
theorem tendsto_trace (B:Basis χ) (hχ:χ^2≠1) :
    Tendsto (fun N:ℕ=>∑'p,c p*(FiniteSpectralCutoffTrace.cusp B N (Nat.cast_nonneg N) (F p) (G p)+
      FiniteSpectralCutoffTrace.continuous χ hχ (-N) N (F p) (G p))) atTop
      (𝓝 (∑'p,(OriginalBilinearInterchange.geometry (χ:=χ) c F G p-
        OriginalBilinearInterchange.residual c F G hχ p))) := by
  apply tendsto_tsum_of_dominated_convergence (hs.mul_left 2)
  · intro p
    simpa only [OriginalBilinearInterchange.geometry,OriginalBilinearInterchange.residual,mul_sub] using
      (FiniteSpectralCutoffConsumer.tendsto_trace B hχ (F p) (G p)).const_mul (c p)
  · apply Eventually.of_forall
    intro N p
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (localized_bound B hχ N (Nat.cast_nonneg N) (-N) N (F p) (G p))
      (norm_nonneg _)).trans_eq (by ring)

end DirichletWeylBound.OriginalBilinearExhaustion
