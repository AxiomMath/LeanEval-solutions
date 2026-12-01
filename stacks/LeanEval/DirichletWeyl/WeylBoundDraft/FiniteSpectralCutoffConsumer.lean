module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteSpectralCutoffLimit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteSpectralCutoffConsumer
open MeasureTheory Filter CompactQuotientL2 OriginalCubicSpectralBasis OriginalReflectionParity
open scoped Topology
variable {q:ℕ} [NeZero q] {χ:DirichletCharacter ℂ q}

/-- Actual cusp-plus-selected truncations converge to the original even pairing
minus its genuine complex residual, with no vanishing or sign assumption. -/
theorem tendsto_trace (B:Basis χ) (hχ:χ^2≠1) (F G:DomainL2 q) :
    Tendsto (fun N:ℕ => FiniteSpectralCutoffTrace.cusp B N (Nat.cast_nonneg N) F G+
      FiniteSpectralCutoffTrace.continuous χ hχ (-N) N F G) atTop
      (𝓝 ((inner ℂ G F+inner ℂ G (OriginalReflection.operator χ F))/2-
        inner ℂ (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ G))
          (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ F)))) := by
  have he : (∑'j,OriginalEvenBilinear.cuspProduct B F G j)+
      (2*Real.pi)⁻¹ • (∫t:ℝ,FiniteSpectralCutoffTrace.density χ hχ F G t)=
      (inner ℂ G F+inner ℂ G (OriginalReflection.operator χ F))/2-
        inner ℂ (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ G))
          (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ F)) := by
    exact eq_sub_iff_add_eq.mpr (OriginalEvenBilinear.identity B hχ F G).symm
  rw [←he]
  exact (FiniteSpectralCutoffLimit.tendsto_cusp B F G).add
    (FiniteSpectralCutoffLimit.tendsto_continuous hχ F G)

/-- A fixed finite arithmetic sum commutes with the genuine spectral exhaustion.
Each arithmetic index retains its own pair of vectors; no cross-index Gram terms appear. -/
theorem tendsto_finite_trace (B:Basis χ) (hχ:χ^2≠1)
    {κ:Type*} (s:Finset κ) (c:κ→ℂ) (F G:κ→DomainL2 q) :
    Tendsto (fun N:ℕ => ∑p∈s,c p*(FiniteSpectralCutoffTrace.cusp B N
      (Nat.cast_nonneg N) (F p) (G p)+FiniteSpectralCutoffTrace.continuous χ hχ
        (-N) N (F p) (G p))) atTop
      (𝓝 (∑p∈s,c p*((inner ℂ (G p) (F p)+inner ℂ (G p)
        (OriginalReflection.operator χ (F p)))/2-
          inner ℂ (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ (G p)))
            (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ (F p)))))) := by
  exact tendsto_finsetSum s (fun p hp => (tendsto_trace B hχ (F p) (G p)).const_mul (c p))

end DirichletWeylBound.FiniteSpectralCutoffConsumer
