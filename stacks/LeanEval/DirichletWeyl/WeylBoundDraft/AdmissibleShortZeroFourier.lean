module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroDyadicFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZeroPlusSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory
namespace DirichletWeylBound.AdmissibleShortZeroFourier
open TriplePhaseFourier DyadicPoisson NormalizedMinusEstimate
open scoped FourierTransform

lemma frequency_eq (c : ℝ) (m : ZeroFrequencyDecay.Frequency) :
    frequency c (fun i=>((ZeroPlusSeries.frequencyEquiv m i):ℝ))=
      MultidimensionalPoisson.latticePoint 3 c⁻¹ (ZeroPlusSeries.frequencyEquiv m) := by
  ext i
  change ((ZeroPlusSeries.frequencyEquiv m i):ℝ)/c=c⁻¹*((ZeroPlusSeries.frequencyEquiv m i):ℝ)
  ring

lemma zero_index (m : ZeroFrequencyDecay.Frequency) (hm : m.1*m.2.1*m.2.2=0) :
    ∃i : Fin 3,((ZeroPlusSeries.frequencyEquiv m i):ℝ)=0 := by
  rcases mul_eq_zero.mp hm with h | h
  · rcases mul_eq_zero.mp h with h | h
    · refine ⟨0, ?_⟩
      change (m.1:ℝ)=0
      exact_mod_cast h
    · refine ⟨1, ?_⟩
      change (m.2.1:ℝ)=0
      exact_mod_cast h
  · refine ⟨2, ?_⟩
    change (m.2.2:ℝ)=0
    exact_mod_cast h

lemma decay_eq (n : DyadicSeries.Scale) {c : ℝ} (hc : 0<c) (m : ZeroFrequencyDecay.Frequency) :
    ZeroFrequencySpatialScale.decay (fun i=>((ZeroPlusSeries.frequencyEquiv m i):ℝ)*scales n i/c)=
      ZeroFrequencyDecay.decayProduct (scales n 0/c) (scales n 1/c) (scales n 2/c) m := by
  have he (i : Fin 3) : |((ZeroPlusSeries.frequencyEquiv m i):ℝ)*scales n i/c|=
      (scales n i/c)*|((ZeroPlusSeries.frequencyEquiv m i):ℝ)| := by
    rw [abs_div,abs_mul,abs_of_pos (scales_pos n i),abs_of_pos hc]
    ring
  simp only [ZeroFrequencySpatialScale.decay]
  simp_rw [he]
  simp [Fin.prod_univ_three,ZeroPlusSeries.frequencyEquiv_apply,
    ZeroFrequencyDecay.decayProduct,GcdDecaySum.decay,mul_comm,mul_assoc]

/-- Exact requested normalized zero-coordinate Fourier bound, with R=1 and a genuinely uniform constant.
The explicit lower-shell constant permits the literal4pi/2T resonance geometry. -/
theorem exists_bound (κ : ℝ) (hκ : 0<κ) : ∃B : ℝ,0<B ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale),
      1≤T → 1≤Δ → Δ≤T → 0<d → 0<c → κ*T≤argumentScale n c →
      ∀m : ZeroFrequencyDecay.Frequency,m.1*m.2.1*m.2.2=0 → ∀b : Bool,
      ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b)
        (MultidimensionalPoisson.latticePoint 3 c⁻¹ (ZeroPlusSeries.frequencyEquiv m))‖≤
      (B*Δ*Real.sqrt (scales n 0*scales n 1*scales n 2))*
        ZeroFrequencyDecay.decayProduct (scales n 0/c) (scales n 1/c) (scales n 2/c) m := by
  obtain ⟨B,hB,hb⟩ := AdmissibleShortZeroDyadicFourier.exists_shell_bound κ hκ
  refine ⟨B,hB,?_⟩
  intro q inst χ T Δ d c n hT hΔ hDT hd hc hX m hm b
  have h := hb q χ T Δ d c n (fun i=>((ZeroPlusSeries.frequencyEquiv m i):ℝ))
    hT hΔ hDT hd hc hX (zero_index m hm) b
  simpa only [frequency_eq,decay_eq n hc m,volumeScale] using h

end DirichletWeylBound.AdmissibleShortZeroFourier
