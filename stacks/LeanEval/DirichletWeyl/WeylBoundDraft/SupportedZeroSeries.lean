module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SupportedZeroFrequencyDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SupportedZeroSeries
open Complex Real MeasureTheory ZeroFrequencyDecay GcdDecaySum

def gcdProduct (q : ℕ) (m : Frequency) : ℝ :=
  (m.1.natAbs.gcd q:ℝ)*((m.2.1.natAbs.gcd q:ℝ)*(m.2.2.natAbs.gcd q:ℝ))

def zeroTerm (G F : Frequency → ℂ) (m : Frequency) : ℂ :=
  if m.1*m.2.1*m.2.2=0 then G m*F m else 0

/-- True Fourier decay and exact arithmetic support give a convergent supported zero-mode sum. -/
theorem weighted_series_bound {q r : ℕ} (hq : q ≠ 0) {a b c K E : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (G F : Frequency → ℂ) (hzero : ∀ m, ¬m.1.natAbs.Coprime r → G m=0)
    (hG : ∀ m, m.1*m.2.1*m.2.2=0 → ‖G m‖ ≤ K*gcdProduct q m)
    (hF : ∀ m, ‖F m‖ ≤ E*decayProduct a b c m) :
    Summable (fun m => ‖zeroTerm G F m‖) ∧
      (∑' m, ‖zeroTerm G F m‖) ≤ K*E*SupportedZeroFrequencyDecay.bound q r a b c := by
  apply SupportedZeroFrequencyDecay.summable_and_tsum_le hq ha hb hc (mul_nonneg hK hE)
  · intro m; exact norm_nonneg _
  · intro m
    by_cases hz : m.1*m.2.1*m.2.2=0
    · by_cases hcp : m.1.natAbs.Coprime r
      · simp only [zeroTerm,SupportedZeroFrequencyDecay.supportedWeight,hz,true_and,ite_true]
        rw [ite_eq_left hcp,norm_mul]
        apply (mul_le_mul (hG m hz) (hF m) (norm_nonneg _) (by unfold gcdProduct; positivity)).trans_eq
        unfold gcdProduct product signedWeight decayProduct
        ring
      · simp [zeroTerm,SupportedZeroFrequencyDecay.supportedWeight,hz,hcp,hzero m hcp]
    · simp [zeroTerm,SupportedZeroFrequencyDecay.supportedWeight,hz]

/-- Both actual arithmetic signs, with the exact minus unit. -/
def arithmetic {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (neg : Bool) (m : Frequency) : ℂ :=
  if neg then ZeroFrequencyDecay.arithmeticTerm (r := r) χ m
    else CompleteCharacterSum.completeSum χ (m.1 : ZMod (q*r)) m.2.1 m.2.2

theorem arithmetic_zero {q r : ℕ} [NeZero q] [NeZero r] (χ : DirichletCharacter ℂ q)
    (neg : Bool) (m : Frequency) (hm : ¬m.1.natAbs.Coprime r) : arithmetic (r := r) χ neg m=0 := by
  cases neg
  · exact CompleteCharacterSum.completeSum_int_eq_zero_of_not_coprime χ _ _ _ hm
  · have h := CompleteCharacterSum.completeSum_int_eq_zero_of_not_coprime (r := r) χ (-m.1) m.2.1 m.2.2
      (by simpa only [Int.natAbs_neg] using hm)
    simpa [arithmetic,ZeroFrequencyDecay.arithmeticTerm,Int.cast_neg] using congrArg (fun z : ℂ => χ (-1)*z) h

theorem exists_arithmetic_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (neg : Bool) (m : Frequency),
      m.1*m.2.1*m.2.2=0 → ‖arithmetic (r := r) χ neg m‖ ≤
        (C*(q:ℝ)^(ε-2)/((q*r:ℕ):ℝ))*gcdProduct q m := by
  obtain ⟨C,hC,hG⟩ := ZeroFrequency.exists_completeSum_bound ε hε
  refine ⟨C,hC,?_⟩
  intro q r _ _ hq χ hχ neg m hz
  cases neg
  · simpa only [arithmetic,Bool.false_eq_true,ite_false,gcdProduct,mul_assoc] using
      hG q r hq χ hχ m.1 m.2.1 m.2.2 hz
  · have hz' : (-m.1)*m.2.1*m.2.2=0 := by rw [neg_mul,neg_mul,hz,neg_zero]
    have h := hG q r hq χ hχ (-m.1) m.2.1 m.2.2 hz'
    have hunit : ‖χ (-1)‖ = 1 := by
      simpa only [Units.val_neg,Units.val_one] using DirichletCharacter.unit_norm_eq_one χ (-1 : (ZMod q)ˣ)
    simpa only [arithmetic,ite_true,ZeroFrequencyDecay.arithmeticTerm,norm_mul,hunit,one_mul,
      Int.cast_neg,Int.natAbs_neg,gcdProduct,mul_assoc] using h

/-- A uniform actual complete-sum consumer, with Fourier input supplied separately. -/
theorem exists_weighted_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (neg : Bool) (a b c E : ℝ),
      0 < a → 0 < b → 0 < c → 0 ≤ E → ∀ F : Frequency → ℂ,
      (∀ m, ‖F m‖ ≤ E*decayProduct a b c m) →
      Summable (fun m => ‖zeroTerm (arithmetic (r := r) χ neg) F m‖) ∧
      (∑' m, ‖zeroTerm (arithmetic (r := r) χ neg) F m‖) ≤
        (C*(q:ℝ)^(ε-2)/((q*r:ℕ):ℝ))*E*SupportedZeroFrequencyDecay.bound q r a b c := by
  obtain ⟨C,hC,hG⟩ := exists_arithmetic_bound ε hε
  refine ⟨C,hC,?_⟩
  intro q r _ _ hq χ hχ neg a b c E ha hb hc hE F hF
  exact weighted_series_bound (NeZero.ne q) ha hb hc (by positivity) hE _ F
    (arithmetic_zero χ neg) (hG q r hq χ hχ neg) hF

end DirichletWeylBound.SupportedZeroSeries
