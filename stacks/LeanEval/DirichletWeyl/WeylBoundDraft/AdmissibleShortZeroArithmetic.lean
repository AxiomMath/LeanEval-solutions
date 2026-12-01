module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.SupportedZeroSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroPlusSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortZeroArithmetic
open Complex Real MeasureTheory HOctantPoisson
open scoped FourierTransform

/-- Both literal NEWshort arithmetic signs agree with the supported zero-series normalization. -/
lemma coefficient_eq {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (b : Bool) (m : ZeroFrequencyDecay.Frequency) :
    AdmissibleShortDyadicPoisson.dualCoefficient (r:=r) χ b (ZeroPlusSeries.frequencyEquiv m)=
      SupportedZeroSeries.arithmetic (r:=r) χ b m := by
  cases b <;> rfl

/-- Literal first-coordinate zero frequencies force the complementary modulus to be one. -/
lemma first_zero_eq_zero {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (b : Bool) (T Δ d : ℝ) (n : DyadicSeries.Scale)
    (m : Frequency) (hm : m 0=0) (hr : r≠1) :
    AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ d n b m=0 := by
  apply AdmissibleShortHArithmetic.term_eq_zero_nonunit χ hχ b T Δ d n m
  simpa only [hm,Int.natAbs_zero,Nat.coprime_zero_left] using hr

/-- The arithmetic6.9 factor for actual NEWshort includes both reciprocal modulus powers.
No prime-field cancellation premise is needed at any zero pattern. -/
theorem exists_term_bound (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (b : Bool) (T Δ d : ℝ)
      (n : DyadicSeries.Scale) (m : ZeroFrequencyDecay.Frequency),m.1*m.2.1*m.2.2=0 →
      ‖AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ d n b (ZeroPlusSeries.frequencyEquiv m)‖≤
        C*(q:ℝ)^(ε-2)/((q*r:ℕ):ℝ)^2*SupportedZeroSeries.gcdProduct q m*
          ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d ((q*r:ℕ):ℝ) n b)
            (MultidimensionalPoisson.latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (ZeroPlusSeries.frequencyEquiv m))‖ := by
  obtain ⟨C,hC,hG⟩ := SupportedZeroSeries.exists_arithmetic_bound ε hε
  refine ⟨C,hC,?_⟩
  intro q r _ _ hq χ hχ b T Δ d n m hm
  have hc : (0:ℝ)<((q*r:ℕ):ℝ) := by exact_mod_cast NeZero.pos (q*r)
  unfold AdmissibleShortDyadicPoisson.term
  rw [coefficient_eq,norm_div,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ ((C*(q:ℝ)^(ε-2)/((q*r:ℕ):ℝ))*SupportedZeroSeries.gcdProduct q m)*
        ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d ((q*r:ℕ):ℝ) n b)
          (MultidimensionalPoisson.latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (ZeroPlusSeries.frequencyEquiv m))‖/((q*r:ℕ):ℝ) := by
      gcongr
      exact hG q r hq χ hχ b m hm
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortZeroArithmetic
