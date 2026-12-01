module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLowBilinearSingle
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFiniteCubicMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowBilinearConsumer
open Real Complex MeasureTheory OriginalReflectionParity OriginalCubicSpectralBasis
open scoped ComplexConjugate

/-- Primitivity supplies the actual positive basis in the full independent-family even trace. -/
theorem realized_families (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1)
    {κ ι : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) (hn : ∀i,0<n i)
    (u : Finset ι) (b : ι→ℂ) (m : ι→ℕ) (hm : ∀j,0<m j)
    (N M : ℕ) (hN : 0<N) (hM : 0<M) (hnN : ∀i,n i≤N) (hmM : ∀j,m j≤M) :
    ∃B : Basis χ,
      Summable (fun j => ‖OriginalLowBilinearSpectrum.cusp T χ s a n u b m B j‖) ∧
      Integrable (OriginalLowBilinearSpectrum.density T χ s a n u b m) ∧
      OriginalLowBilinearGeometry.geometry T χ s a n u b m=
        (∑'j,OriginalLowBilinearSpectrum.cusp T χ s a n u b m B j)+
        (2*Real.pi)⁻¹ • (∫t:ℝ,OriginalLowBilinearSpectrum.density T χ s a n u b m t)+
        inner ℂ (OriginalFrickeChannelParseval.residual χ hχ
          (evenPart χ (OriginalLowTestHilbert.vector T hT χ u b m hm)))
          (OriginalFrickeChannelParseval.residual χ hχ
            (evenPart χ (OriginalLowTestHilbert.vector T hT χ s a n hn))) := by
  obtain ⟨B⟩ := OriginalCubicSpectralBasis.nonempty χ hprimitive
  exact ⟨B,OriginalLowBilinearSpectrum.summable_cusp T hT χ s a n hn u b m hm B,
    OriginalLowBilinearSpectrum.integrable_density T hT χ s a n hn u b m hm hχ N M hN hM hnN hmM,
    OriginalLowBilinearSpectrum.identity T hT χ s a n hn u b m hm B hχ N M hN hM hnN hmM⟩

/-- The exact pre-AFE canonical product is the raw harmonic multiplier used by the cubic moment. -/
lemma cusp_eq_multiplier (T : ℝ) {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (B : Basis χ) (n m : ℕ) (j : B.ι) : OriginalLowBilinearSingle.cusp T B n m j=
      if B.parity j=1 then
        OriginalFiniteCubicMoment.multiplier B (fun lam => (OriginalLowSpectralWeight.weight T lam:ℂ)) j*
          OriginalHeckeNormalization.coefficient χ (B.vector j) (B.lam j) (B.he j) n*
          OriginalHeckeNormalization.coefficient χ (B.vector j) (B.lam j) (B.he j) m
      else 0 := by
  simp only [OriginalLowBilinearSingle.cusp,OriginalFiniteCubicMoment.multiplier,Complex.ofReal_mul]

/-- Positive indices have a realized actual bilinear trace; both signed modulus series converge
absolutely, all cusp branches remain, and the selected orientation is unchanged. -/
theorem realized_pair (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1)
    (n m : ℕ) (hn : 0<n) (hm : 0<m) :
    ∃B : Basis χ,
      Summable (fun r:ℕ+ => ‖OriginalLowPlusTerm.term T χ n m r‖) ∧
      Summable (fun r:ℕ+ => ‖OriginalOppositeModulusLimit.term χ n m
        (OriginalKLLowTest.seed T) (OriginalKLLowTest.seed T) r‖) ∧
      Summable (fun j => ‖OriginalLowBilinearSingle.cusp T B n m j‖) ∧
      Integrable (OriginalLowBilinearSingle.density T χ n m) ∧
      OriginalLowBilinearSingle.geometry T χ n m=
        (∑'j,OriginalLowBilinearSingle.cusp T B n m j)+
        (2*Real.pi)⁻¹ • (∫t:ℝ,OriginalLowBilinearSingle.density T χ n m t)+
        inner ℂ (OriginalFrickeChannelParseval.residual χ hχ
          (evenPart χ (OriginalLowBilinearSingle.vector T hT χ m hm)))
          (OriginalFrickeChannelParseval.residual χ hχ
            (evenPart χ (OriginalLowBilinearSingle.vector T hT χ n hn))) := by
  obtain ⟨B⟩ := OriginalCubicSpectralBasis.nonempty χ hprimitive
  exact ⟨B,OriginalLowPlusTerm.summable_norm T hT χ n m hn hm,
    OriginalLowBilinearGeometry.summable_opposite T hT χ n m hn hm,
    OriginalLowBilinearSingle.summable_cusp T hT χ n m hn hm B,
    OriginalLowBilinearSingle.integrable_density T hT χ n m hn hm hχ,
    OriginalLowBilinearSingle.identity T hT χ n m hn hm B hχ⟩

end DirichletWeylBound.OriginalLowBilinearConsumer
