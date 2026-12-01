module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualZeroModulus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ZeroMinusAllRange
open DyadicPoisson NormalizedMinusEstimate SupportedZeroFourier

lemma argument_band_lower (n : DyadicSeries.Scale) {c C : ℝ}
    (hc : 0<c) (_hC : 0<C) (hband : c≤2*C) : argumentScale n C/2≤argumentScale n c := by
  unfold argumentScale
  calc
    _ = Real.sqrt (volumeScale n)/(2*C) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hc hband

lemma large_nonneg (q r : ℕ) (n : DyadicSeries.Scale) {T c A ε : ℝ}
    (hT : 1≤T) (hc : 0<c) (hX : 1≤argumentScale n c) : 0≤largeBound q r T c n A ε := by
  have h0 := ZeroMinusSeries.decayScale_pos n hT hc hX 0
  have h1 := ZeroMinusSeries.decayScale_pos n hT hc hX 1
  have h2 := ZeroMinusSeries.decayScale_pos n hT hc hX 2
  unfold largeBound SupportedZeroFrequencyDecay.bound SupportedZeroFrequencyDecay.nonzeroMass ZeroFrequencyDecay.mass
  split_ifs <;> positivity

/-- The fourth inverse power is retained uniformly over the entire modulus band. -/
lemma retain_decay (q r : ℕ) (n : DyadicSeries.Scale) {T c C ε : ℝ}
    (hT : 1≤T) (hc : 0<c) (hC : 0<C) (hband : c≤2*C) (hX : 1≤argumentScale n c) :
    largeBound q r T c n 4 ε/c ≤
      (1+argumentScale n C/T/2)⁻¹^4*(largeBound q r T c n 0 ε/c) := by
  have hT0 : 0<T := by positivity
  have harg : 0<argumentScale n C := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hC
  have hF : 0<1+argumentScale n C/T/2 := by positivity
  have hloc : 1+argumentScale n C/T/2≤1+argumentScale n c/T := by
    have h := div_le_div_of_nonneg_right (argument_band_lower n hc hC hband) hT0.le
    calc
      _ = 1+argumentScale n C/2/T := by ring
      _ ≤ _ := by linarith
  have hdec : (1+argumentScale n c/T)^(-(4:ℝ))≤(1+argumentScale n C/T/2)⁻¹^4 := by
    rw [Real.rpow_neg (by positivity : 0≤1+argumentScale n c/T),Real.rpow_ofNat,← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hF hloc) 4
  have hbase := div_nonneg (large_nonneg q r n (A := 0) (ε := ε) hT hc hX) hc.le
  have he : largeBound q r T c n 4 ε/c =
      (1+argumentScale n c/T)^(-(4:ℝ))*(largeBound q r T c n 0 ε/c) := by
    unfold largeBound
    simp only [neg_zero,Real.rpow_zero]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hdec hbase

/-- No upper bound on X is needed: the retained decay pays for the enlarged
physical coefficient. All arithmetic support and the external modulus weight remain exact. -/
theorem sum_large_bound (q : ℕ) (hq : 0<q) (s : Finset ℕ) (n : DyadicSeries.Scale)
    {T C D ε : ℝ} (hT : 1≤T) (hD : 1≤D) (hC : (q:ℝ)/2≤C)
    (hpair : scales n 1*scales n 2≤(q:ℝ)^2*T^2*D^2)
    (hs : ∀r∈s,0<r ∧ C/2≤(q:ℝ)*r ∧ (q:ℝ)*r≤2*C)
    (hlarge : ∀r∈s,1≤argumentScale n ((q*r:ℕ):ℝ)) :
    (∑r∈s,largeBound q r T ((q*r:ℕ):ℝ) n 4 ε/((q*r:ℕ):ℝ))≤
      19008*T^13*D^4*(q.divisors.card:ℝ)^2*(q:ℝ)^ε := by
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hC0 : 0<C := lt_of_lt_of_le (by positivity) hC
  have hT0 : 0<T := by positivity
  have hD0 : 0<D := by positivity
  have harg : 0<argumentScale n C := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hC0
  let F : ℝ := 1+argumentScale n C/T/2
  have hF : 1≤F := by dsimp [F];exact le_add_of_nonneg_right (by positivity)
  have hF0 : 0<F := by positivity
  have hDF : D≤2*D*F := by nlinarith
  have hDF1 : 1≤2*D*F := hD.trans hDF
  have hX : argumentScale n C≤T^2*(2*D*F) := by
    have hTD : 1≤T*D := by nlinarith [mul_le_mul hT hD (by norm_num : (0:ℝ)≤1) hT0.le]
    have hid : 2*T*F=2*T+argumentScale n C := by dsimp [F];field_simp
    have hm := mul_le_mul_of_nonneg_right hTD (by positivity : 0≤2*T*F)
    nlinarith
  have hp : scales n 1*scales n 2≤(q:ℝ)^2*T^2*(2*D*F)^2 := hpair.trans (by gcongr)
  have hb := SupportedZeroModulus.sum_large_bound (ε := ε) q hq s n hT hDF1
    (by norm_num : (0:ℝ)≤0) hC hp hX hs hlarge
  calc
    _ ≤ ∑r∈s,F⁻¹^4*(largeBound q r T ((q*r:ℕ):ℝ) n 0 ε/((q*r:ℕ):ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      have hc : (0:ℝ)<((q*r:ℕ):ℝ) := by have := (hs r hr).1;positivity
      exact retain_decay q r n hT hc hC0 (by simpa only [Nat.cast_mul] using (hs r hr).2.2) (hlarge r hr)
    _ = F⁻¹^4*(∑r∈s,largeBound q r T ((q*r:ℕ):ℝ) n 0 ε/((q*r:ℕ):ℝ)) := by rw [Finset.mul_sum]
    _ ≤ F⁻¹^4*(1188*T^13*(2*D*F)^4*(q.divisors.card:ℝ)^2*(q:ℝ)^ε) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp;ring

/-- Actual corrected-minus zero mass, summed over every zero pattern and modulus,
with no X restriction and no finite-field cancellation hypothesis. -/
theorem exists_large_mass_bound {ε : ℝ} (hε : 0<ε) :
    ∃K : ℝ,0<K ∧ ∀(q : ℕ) [NeZero q],0<q → q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀T d C D : ℝ,
      1≤T → 0<d → 1≤D → (q:ℝ)/2≤C → ∀n : DyadicSeries.Scale,
      scales n 1*scales n 2≤(q:ℝ)^2*T^2*D^2 → ∀s : Finset ℕ,
      (∀r∈s,0<r ∧ C/2≤(q:ℝ)*r ∧ (q:ℝ)*r≤2*C) →
      (∀r∈s,1≤argumentScale n ((q*r:ℕ):ℝ)) →
      (∑r∈s,ActualZeroModulus.mass χ T d n true r)≤
        K*T^13*D^4*(q.divisors.card:ℝ)^2*(q:ℝ)^ε := by
  obtain ⟨K,hK,hb⟩ := SupportedZeroFourier.exists_large_minus_bound (A := 4) (by norm_num) hε
  refine ⟨19008*K,by positivity,?_⟩
  intro q _ hq0 hq χ hχ T d C D hT hd hD hC n hpair s hs hlarge
  have hp (r : ℕ) (hr : r∈s) : ActualZeroModulus.mass χ T d n true r≤
      K*(largeBound q r T ((q*r:ℕ):ℝ) n 4 ε/((q*r:ℕ):ℝ)) := by
    have hr0 := (hs r hr).1
    let : NeZero r := ⟨hr0.ne'⟩
    have hc : (0:ℝ)<((q*r:ℕ):ℝ) := by positivity
    have hf := (hb q r hq χ hχ T d n hT hd (hlarge r hr)).2
    unfold ActualZeroModulus.mass
    simp only [dite_eq_right hr0.ne',ite_true]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hf hc.le
  calc
    _ ≤ ∑r∈s,K*(largeBound q r T ((q*r:ℕ):ℝ) n 4 ε/((q*r:ℕ):ℝ)) := Finset.sum_le_sum hp
    _ = K*(∑r∈s,largeBound q r T ((q*r:ℕ):ℝ) n 4 ε/((q*r:ℕ):ℝ)) := by rw [Finset.mul_sum]
    _ ≤ K*(19008*T^13*D^4*(q.divisors.card:ℝ)^2*(q:ℝ)^ε) :=
      mul_le_mul_of_nonneg_left (sum_large_bound q hq0 s n hT hD hC hpair hs hlarge) hK.le
    _ = _ := by ring

end DirichletWeylBound.ZeroMinusAllRange
