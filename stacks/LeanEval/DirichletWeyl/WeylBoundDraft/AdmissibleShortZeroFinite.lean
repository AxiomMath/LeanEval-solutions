module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortZeroFinite
open Complex Real MeasureTheory HOctantPoisson
open scoped FourierTransform

/-- The literal NEWshort zero modes in any finite modulus set and frequency set. -/
def finite {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ d : ℝ)
    (n : DyadicSeries.Scale) (s : Finset ℕ+) (S : Finset Frequency) : ℂ :=
  ∑r∈s,∑m∈S,zeroPart (AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b r) m

/-- Uniform frequency truncation costs nothing in the positive majorant. -/
theorem exists_bound (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q],q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀ (b : Bool) (T Δ d : ℝ)
      (n : DyadicSeries.Scale) (s : Finset ℕ+) (S : Finset Frequency)
      (a : ℕ+ → Fin 3 → ℝ) (E : ℕ+ → ℝ),
      (∀r∈s,∀i,0<a r i) → (∀r∈s,0≤E r) →
      (∀r∈s,∀m : ZeroFrequencyDecay.Frequency,m.1*m.2.1*m.2.2=0 →
        ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d ((q*r.val:ℕ):ℝ) n b)
          (MultidimensionalPoisson.latticePoint 3 (((q*r.val:ℕ):ℝ)⁻¹) (ZeroPlusSeries.frequencyEquiv m))‖≤
            E r*ZeroFrequencyDecay.decayProduct (a r 0) (a r 1) (a r 2) m) →
      ‖finite χ b T Δ d n s S‖≤
        ∑r∈s,C*(q:ℝ)^(ε-2)/((q*r.val:ℕ):ℝ)^2*E r*
          SupportedZeroFrequencyDecay.bound q r.val (a r 0) (a r 1) (a r 2) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortZeroSeries.exists_bound ε hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ b T Δ d n s S a E ha hE hF
  calc
    _ ≤ ∑r∈s,‖∑m∈S,zeroPart (AdmissibleShortDyadicPoisson.positiveTerm χ T Δ d n b r) m‖ :=
      norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro r hr
      letI : NeZero r.val := ⟨r.ne_zero⟩
      obtain ⟨hsm,ht⟩ := hb q r.val hq χ hχ b T Δ d n (a r 0) (a r 1) (a r 2) (E r)
        (ha r hr 0) (ha r hr 1) (ha r hr 2) (hE r hr) (hF r hr)
      calc
        _ ≤ ∑m∈S,‖zeroPart (AdmissibleShortDyadicPoisson.term (r:=r.val) χ T Δ d n b) m‖ := norm_sum_le _ _
        _ ≤ ∑'m : Frequency,‖zeroPart (AdmissibleShortDyadicPoisson.term (r:=r.val) χ T Δ d n b) m‖ :=
          Summable.sum_le_tsum S (fun m _=>norm_nonneg _) hsm
        _ ≤ _ := ht

/-- The original retained zero residual is exactly this finite specialization. -/
lemma actual_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : Bool) (T Δ d : ℝ)
    (n : DyadicSeries.Scale) (R M : ℕ) :
    AdmissibleShortHDecomposition.zeroResidual χ b T Δ d n R M=
      finite χ b T Δ d n (PositiveFourReindex.initial R) (FrequencyLatticeTail.box (M:ℝ)) := rfl

end DirichletWeylBound.AdmissibleShortZeroFinite
