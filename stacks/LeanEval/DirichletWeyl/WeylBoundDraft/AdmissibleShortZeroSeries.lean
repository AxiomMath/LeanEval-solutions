module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroArithmetic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortZeroSeries
open Complex Real MeasureTheory HOctantPoisson
open scoped FourierTransform

lemma zeroPart_pair (f : Frequency → ℂ) (m : ZeroFrequencyDecay.Frequency) :
    zeroPart f (ZeroPlusSeries.frequencyEquiv m)=
      if m.1*m.2.1*m.2.2=0 then f (ZeroPlusSeries.frequencyEquiv m) else 0 := by
  have he : (∀i : Fin 3,ZeroPlusSeries.frequencyEquiv m i≠0) ↔ m.1*m.2.1*m.2.2≠0 := by
    change (∀i : Fin 3, ![m.1,m.2.1,m.2.2] i≠0) ↔ _
    simp [Fin.forall_fin_succ,mul_ne_zero_iff,and_assoc]
  unfold zeroPart
  simp only [he, ite_not]

/-- Actual NEWshort zero modes have a full anisotropic arithmetic/Fourier consumer.
Only the literal zero-frequency Fourier estimate is assumed; all signs, gcd sums, the r=1
exception and both reciprocal modulus factors are proved and preserved. -/
theorem exists_bound (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (q r : ℕ) [NeZero q] [NeZero r],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (b : Bool) (T Δ d : ℝ)
      (n : DyadicSeries.Scale) (a1 a2 a3 E : ℝ),0<a1 → 0<a2 → 0<a3 → 0≤E →
      (∀ m : ZeroFrequencyDecay.Frequency,m.1*m.2.1*m.2.2=0 →
        ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d ((q*r:ℕ):ℝ) n b)
          (MultidimensionalPoisson.latticePoint 3 (((q*r:ℕ):ℝ)⁻¹) (ZeroPlusSeries.frequencyEquiv m))‖≤
            E*ZeroFrequencyDecay.decayProduct a1 a2 a3 m) →
      Summable (fun m : Frequency => ‖zeroPart (AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ d n b) m‖) ∧
      (∑'m : Frequency,‖zeroPart (AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ d n b) m‖)≤
        C*(q:ℝ)^(ε-2)/((q*r:ℕ):ℝ)^2*E*SupportedZeroFrequencyDecay.bound q r a1 a2 a3 := by
  obtain ⟨C,hC,hG⟩ := AdmissibleShortZeroArithmetic.exists_term_bound ε hε
  refine ⟨C,hC,?_⟩
  intro q r _ _ hq χ hχ b T Δ d n a1 a2 a3 E ha1 ha2 ha3 hE hF
  let K : ℝ := C*(q:ℝ)^(ε-2)/((q*r:ℕ):ℝ)^2
  have hK : 0≤K := by dsimp [K];positivity
  let f : ZeroFrequencyDecay.Frequency → ℝ := fun m =>
    ‖zeroPart (AdmissibleShortDyadicPoisson.term (r:=r) χ T Δ d n b) (ZeroPlusSeries.frequencyEquiv m)‖
  have hp (m : ZeroFrequencyDecay.Frequency) : f m≤(K*E)*SupportedZeroFrequencyDecay.supportedWeight q r a1 a2 a3 m := by
    dsimp [f]
    rw [zeroPart_pair]
    by_cases hz : m.1*m.2.1*m.2.2=0
    · by_cases hcp : m.1.natAbs.Coprime r
      · simp only [hz,ite_true]
        rw [SupportedZeroFrequencyDecay.supportedWeight,if_pos ⟨hz,hcp⟩]
        calc
          _ ≤ K*SupportedZeroSeries.gcdProduct q m*
              (E*ZeroFrequencyDecay.decayProduct a1 a2 a3 m) := by
            apply (hG q r hq χ hχ b T Δ d n m hz).trans
            apply mul_le_mul_of_nonneg_left (hF m hz)
            exact mul_nonneg hK (by unfold SupportedZeroSeries.gcdProduct;positivity)
          _ = _ := by
            unfold SupportedZeroSeries.gcdProduct ZeroFrequencyDecay.product GcdDecaySum.signedWeight ZeroFrequencyDecay.decayProduct
            ring
      · have ht := AdmissibleShortHArithmetic.term_eq_zero_nonunit (r:=r) χ hχ b T Δ d n
          (ZeroPlusSeries.frequencyEquiv m) hcp
        simp only [hz,ite_true,ht,norm_zero,SupportedZeroFrequencyDecay.supportedWeight,hcp,and_false,ite_false,mul_zero,le_refl]
    · simp only [hz,ite_false,norm_zero,SupportedZeroFrequencyDecay.supportedWeight,false_and,mul_zero,le_refl]
  obtain ⟨hs,hb⟩ := SupportedZeroFrequencyDecay.summable_and_tsum_le (NeZero.ne q)
    ha1 ha2 ha3 (mul_nonneg hK hE) f (fun _ => norm_nonneg _) hp
  constructor
  · exact ZeroPlusSeries.frequencyEquiv.summable_iff.mp hs
  · rw [←ZeroPlusSeries.frequencyEquiv.tsum_eq]
    exact hb

end DirichletWeylBound.AdmissibleShortZeroSeries
