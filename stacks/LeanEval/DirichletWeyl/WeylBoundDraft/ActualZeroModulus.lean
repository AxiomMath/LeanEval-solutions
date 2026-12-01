module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SupportedZeroModulus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualZeroModulus
open DyadicPoisson NormalizedMinusEstimate

/-- The literal zero-frequency mass with its external Kuznetsov modulus weight. -/
def mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (minus : Bool) (r : ℕ) : ℝ :=
  if hr : r=0 then 0 else
    let : NeZero r := ⟨hr⟩
    (∑' m, ‖if minus then ZeroMinusSeries.zeroTerm (r := r) χ T d n m
      else ZeroPlusSeries.zeroTerm (r := r) χ T d n m‖) / ((q*r:ℕ):ℝ)

theorem mass_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (minus : Bool) (r : ℕ) : 0 ≤ mass χ T d n minus r := by
  unfold mass
  split_ifs <;> positivity

theorem exists_low_bound (L : ℝ) (hL : 0 ≤ L) {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], 2 ≤ q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (T d C D : ℝ),
      1 ≤ T → T ≤ q → 0 < d → 1 ≤ D → (q:ℝ)/2 ≤ C →
      ∀ n : DyadicSeries.Scale,
      scales n 1*scales n 2 ≤ (q:ℝ)^2*T^2*D^2 → argumentScale n C ≤ T^2*D →
      ∀ (s : Finset ℕ) (minus : Bool),
      (∀ r ∈ s, 0 < r ∧ C/2 ≤ (q:ℝ)*r ∧ (q:ℝ)*r ≤ 2*C) →
      (∀ r ∈ s, ((q*r:ℕ):ℝ) ≤ (q:ℝ)^L) →
      (minus=true → ∀ r ∈ s, argumentScale n ((q*r:ℕ):ℝ) < 1) →
      (∑ r ∈ s, mass χ T d n minus r) ≤
        K*T^11*D^4*(q.divisors.card:ℝ)^2*(q:ℝ)^(ε+κ) := by
  let δ := InteriorShiftLoss.shift κ L
  have hδ := InteriorShiftLoss.shift_pos hκ hL
  have hδ1 := InteriorShiftLoss.shift_lt_half κ L
  obtain ⟨Cp,hCp,hp⟩ := SupportedZeroFourier.exists_plus_bound hδ hδ1 hε
  obtain ⟨Cm,hCm,hm⟩ := SupportedZeroFourier.exists_small_minus_bound hδ hδ1 hε
  refine ⟨1188*max Cp Cm,by positivity,?_⟩
  intro q _ hq2 hq χ hχ T d C D hT hTq hd hD hC n hpair hX s minus hs hcap hsmall
  have hsum := SupportedZeroModulus.sum_low_bound (ε := ε) q hq2 s n hT hTq hD hC hL hκ hpair hX hs hcap
  have hpoint (r : ℕ) (hr : r ∈ s) : mass χ T d n minus r ≤
      max Cp Cm*(SupportedZeroFourier.lowBound q r T ((q*r:ℕ):ℝ) n δ ε / ((q*r:ℕ):ℝ)) := by
    have hr0 := (hs r hr).1
    let : NeZero r := ⟨hr0.ne'⟩
    have hc : (0:ℝ) < ((q*r:ℕ):ℝ) := by positivity
    have harg : 0 < argumentScale n ((q*r:ℕ):ℝ) := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
    have hb : 0 ≤ SupportedZeroFourier.lowBound q r T ((q*r:ℕ):ℝ) n δ ε := by
      unfold SupportedZeroFourier.lowBound SupportedZeroFrequencyDecay.bound SupportedZeroFrequencyDecay.nonzeroMass ZeroFrequencyDecay.mass
      have h0 := ZeroPlusSeries.decayScale_pos n hT hc 0
      have h1 := ZeroPlusSeries.decayScale_pos n hT hc 1
      have h2 := ZeroPlusSeries.decayScale_pos n hT hc 2
      split_ifs <;> positivity
    cases minus with
    | false =>
      have hf := (hp q r hq χ hχ T d n hT hd).2
      unfold mass
      simp only [dite_eq_right hr0.ne',Bool.false_eq_true,ite_false]
      have hfdiv := div_le_div_of_nonneg_right hf hc.le
      rw [mul_div_assoc] at hfdiv
      have h := hfdiv.trans
        (mul_le_mul_of_nonneg_right (le_max_left Cp Cm) (div_nonneg hb hc.le))
      simpa only [mul_div_assoc] using h
    | true =>
      have hf := (hm q r hq χ hχ T d n hT hd (hsmall rfl r hr)).2
      unfold mass
      simp only [dite_eq_right hr0.ne',ite_true]
      have hfdiv := div_le_div_of_nonneg_right hf hc.le
      rw [mul_div_assoc] at hfdiv
      have h := hfdiv.trans
        (mul_le_mul_of_nonneg_right (le_max_right Cp Cm) (div_nonneg hb hc.le))
      simpa only [mul_div_assoc] using h
  calc
    _ ≤ ∑ r ∈ s, max Cp Cm*(SupportedZeroFourier.lowBound q r T ((q*r:ℕ):ℝ) n δ ε / ((q*r:ℕ):ℝ)) := Finset.sum_le_sum hpoint
    _ = max Cp Cm * (∑ r ∈ s, SupportedZeroFourier.lowBound q r T ((q*r:ℕ):ℝ) n δ ε / ((q*r:ℕ):ℝ)) := by rw [Finset.mul_sum]
    _ ≤ max Cp Cm*(1188*T^11*D^4*(q.divisors.card:ℝ)^2*(q:ℝ)^(ε+κ)) := by gcongr
    _ = _ := by ring

theorem exists_large_minus_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], 0 < q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ (T d C D : ℝ),
      1 ≤ T → 0 < d → 1 ≤ D → (q:ℝ)/2 ≤ C →
      ∀ n : DyadicSeries.Scale,
      scales n 1*scales n 2 ≤ (q:ℝ)^2*T^2*D^2 → argumentScale n C ≤ T^2*D →
      ∀ s : Finset ℕ,
      (∀ r ∈ s, 0 < r ∧ C/2 ≤ (q:ℝ)*r ∧ (q:ℝ)*r ≤ 2*C) →
      (∀ r ∈ s, 1 ≤ argumentScale n ((q*r:ℕ):ℝ)) →
      (∑ r ∈ s, mass χ T d n true r) ≤
        K*T^13*D^4*(q.divisors.card:ℝ)^2*(q:ℝ)^ε := by
  obtain ⟨Cm,hCm,hm⟩ := SupportedZeroFourier.exists_large_minus_bound (A := 1) (by norm_num) hε
  refine ⟨1188*Cm,by positivity,?_⟩
  intro q _ hq0 hq χ hχ T d C D hT hd hD hC n hpair hX s hs hlarge
  have hsum := SupportedZeroModulus.sum_large_bound (ε := ε) q hq0 s n hT hD (by norm_num : (0:ℝ) ≤ 1) hC hpair hX hs hlarge
  have hpoint (r : ℕ) (hr : r ∈ s) : mass χ T d n true r ≤
      Cm*(SupportedZeroFourier.largeBound q r T ((q*r:ℕ):ℝ) n 1 ε / ((q*r:ℕ):ℝ)) := by
    have hr0 := (hs r hr).1
    let : NeZero r := ⟨hr0.ne'⟩
    have hc : (0:ℝ) < ((q*r:ℕ):ℝ) := by positivity
    have hf := (hm q r hq χ hχ T d n hT hd (hlarge r hr)).2
    unfold mass
    simp only [dite_eq_right hr0.ne',ite_true]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hf hc.le
  calc
    _ ≤ ∑ r ∈ s, Cm*(SupportedZeroFourier.largeBound q r T ((q*r:ℕ):ℝ) n 1 ε / ((q*r:ℕ):ℝ)) := Finset.sum_le_sum hpoint
    _ = Cm*(∑ r ∈ s, SupportedZeroFourier.largeBound q r T ((q*r:ℕ):ℝ) n 1 ε / ((q*r:ℕ):ℝ)) := by rw [Finset.mul_sum]
    _ ≤ Cm*(1188*T^13*D^4*(q.divisors.card:ℝ)^2*(q:ℝ)^ε) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.ActualZeroModulus
