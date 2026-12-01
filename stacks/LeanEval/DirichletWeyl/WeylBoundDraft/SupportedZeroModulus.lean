module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SupportedZeroFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.SupportedZeroCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.InteriorShiftLoss

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SupportedZeroModulus
open DyadicPoisson NormalizedMinusEstimate SupportedZeroCoefficient

/-- The normalized natural dyadic volume is always at least one. -/
theorem scales_one_le (n : DyadicSeries.Scale) (i : Fin 3) : 1 ≤ scales n i :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem volume_one_le (n : DyadicSeries.Scale) : 1 ≤ volumeScale n := by
  unfold volumeScale
  have h0 := scales_one_le n 0
  have h1 := scales_one_le n 1
  have h2 := scales_one_le n 2
  nlinarith [mul_le_mul h0 h1 (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ scales n 0),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg (scales_pos n 0).le (scales_pos n 1).le)]

theorem argument_lower (n : DyadicSeries.Scale) {q c L : ℝ} (hq : 0 < q)
    (hc : 0 < c) (hcap : c ≤ q^L) : q^(-L) ≤ argumentScale n c := by
  have hs : 1 ≤ Real.sqrt (volumeScale n) := by simpa using Real.sqrt_le_sqrt (volume_one_le n)
  rw [Real.rpow_neg hq.le]
  exact (inv_anti₀ hc hcap).trans (by
    unfold argumentScale
    rw [le_div_iff₀ hc]
    simpa only [inv_mul_cancel₀ hc.ne'] using hs)

/-- Absorb the genuine interior-shift loss before the modulus summation. -/
theorem low_bound_le (q r : ℕ) (hq : 2 ≤ q) (hr : 0 < r) (n : DyadicSeries.Scale)
    {T L ε κ : ℝ} (hT : 1 ≤ T) (hTq : T ≤ q) (hL : 0 ≤ L) (hκ : 0 < κ)
    (hcap : ((q*r:ℕ):ℝ) ≤ (q:ℝ)^L) :
    SupportedZeroFourier.lowBound q r T ((q*r:ℕ):ℝ) n (InteriorShiftLoss.shift κ L) ε / ((q*r:ℕ):ℝ) ≤
      (q:ℝ)^(ε+κ)*T*coefficient q r (scales n) (T+argumentScale n ((q*r:ℕ):ℝ)) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hc : (0:ℝ) < ((q*r:ℕ):ℝ) := by positivity
  have hX : 0 < argumentScale n ((q*r:ℕ):ℝ) := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  have hshift := InteriorShiftLoss.chosen_power_loss hκ hL hq1 hT hTq hX (argument_lower n hq0 hc hcap)
  have hb : 0 ≤ SupportedZeroFrequencyDecay.bound q r
      (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 0)
      (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 1)
      (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 2) := by
    unfold SupportedZeroFrequencyDecay.bound SupportedZeroFrequencyDecay.nonzeroMass ZeroFrequencyDecay.mass
    have h0 := ZeroPlusSeries.decayScale_pos n hT hc 0
    have h1 := ZeroPlusSeries.decayScale_pos n hT hc 1
    have h2 := ZeroPlusSeries.decayScale_pos n hT hc 2
    split_ifs <;> positivity
  unfold SupportedZeroFourier.lowBound
  calc
    _ = ((q:ℝ)^(ε-2)/((q*r:ℕ):ℝ))*Real.sqrt (volumeScale n)*
        ((argumentScale n ((q*r:ℕ):ℝ))^(1-2*InteriorShiftLoss.shift κ L)*T^(1+2*InteriorShiftLoss.shift κ L))*
        SupportedZeroFrequencyDecay.bound q r
          (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 0)
          (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 1)
          (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 2) / ((q*r:ℕ):ℝ) := by ring
    _ ≤ ((q:ℝ)^(ε-2)/((q*r:ℕ):ℝ))*Real.sqrt (volumeScale n)*
        (argumentScale n ((q*r:ℕ):ℝ)*T*(q:ℝ)^κ)*
        SupportedZeroFrequencyDecay.bound q r
          (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 0)
          (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 1)
          (ZeroPlusSeries.decayScale n T ((q*r:ℕ):ℝ) 2) / ((q*r:ℕ):ℝ) := by gcongr
    _ = _ := by
      rw [Real.rpow_sub hq0,Real.rpow_add hq0]
      norm_num only [Real.rpow_ofNat]
      unfold coefficient ZeroPlusSeries.decayScale argumentScale
      simp only [Nat.cast_mul]
      have hv := Real.sq_sqrt (volumeScale_pos n).le
      unfold volumeScale at hv ⊢
      field_simp
      rw [hv]

theorem height_bounds (n : DyadicSeries.Scale) {c C T D : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hband : C/2 ≤ c) (hT : 1 ≤ T) (hD : 1 ≤ D)
    (hX : argumentScale n C ≤ T^2*D) :
    (0 ≤ T+argumentScale n c ∧ T+argumentScale n c ≤ 3*T^3*D) ∧
    (0 ≤ 1+argumentScale n c*T ∧ 1+argumentScale n c*T ≤ 3*T^3*D) := by
  have hT0 : 0 ≤ T := by positivity
  have hD0 : 0 ≤ D := by positivity
  have harg : 0 ≤ argumentScale n c := by unfold argumentScale; positivity
  have hlocal : argumentScale n c ≤ 2*T^2*D := by
    unfold argumentScale at hX ⊢
    rw [div_le_iff₀ hc]
    have h := (div_le_iff₀ hC).mp hX
    have hh := mul_le_mul_of_nonneg_right (show C ≤ 2*c by linarith) (by positivity : 0 ≤ T^2*D)
    nlinarith
  have hT2 : T ≤ T^2 := by nlinarith
  have hT23 : T^2 ≤ T^3 := by nlinarith [mul_le_mul_of_nonneg_right hT2 hT0]
  have hTD := mul_le_mul_of_nonneg_right hT23 hD0
  have hsmall : T ≤ T^3*D := by
    have h := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ T^3)
    nlinarith
  constructor
  · constructor
    · positivity
    · nlinarith
  · constructor
    · positivity
    · have h := mul_le_mul_of_nonneg_right hlocal hT0
      nlinarith

theorem sum_low_bound (q : ℕ) (hq : 2 ≤ q) (s : Finset ℕ) (n : DyadicSeries.Scale)
    {T C D L ε κ : ℝ} (hT : 1 ≤ T) (hTq : T ≤ q) (hD : 1 ≤ D)
    (hC : (q:ℝ)/2 ≤ C) (hL : 0 ≤ L) (hκ : 0 < κ)
    (hpair : scales n 1*scales n 2 ≤ (q:ℝ)^2*T^2*D^2)
    (hX : argumentScale n C ≤ T^2*D)
    (hs : ∀ r ∈ s, 0 < r ∧ C/2 ≤ (q:ℝ)*r ∧ (q:ℝ)*r ≤ 2*C)
    (hcap : ∀ r ∈ s, ((q*r:ℕ):ℝ) ≤ (q:ℝ)^L) :
    (∑ r ∈ s, SupportedZeroFourier.lowBound q r T ((q*r:ℕ):ℝ) n
      (InteriorShiftLoss.shift κ L) ε / ((q*r:ℕ):ℝ)) ≤
      1188*T^11*D^4*(q.divisors.card:ℝ)^2*(q:ℝ)^(ε+κ) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hR (r : ℕ) (hr : r ∈ s) : 0 ≤ T+argumentScale n ((q*r:ℕ):ℝ) ∧
      T+argumentScale n ((q*r:ℕ):ℝ) ≤ 3*T^3*D := by
    have hc : (0:ℝ) < ((q*r:ℕ):ℝ) := by have := (hs r hr).1; positivity
    apply (height_bounds n hc hC0 _ hT hD hX).1
    simpa only [Nat.cast_mul] using (hs r hr).2.1
  have h := physical_sum_le s q (by omega) (scales n) (scales_one_le n)
    (fun r => T+argumentScale n ((q*r:ℕ):ℝ)) hC hT hD hpair hX hs hR
  calc
    _ ≤ ∑ r ∈ s, (q:ℝ)^(ε+κ)*T*coefficient q r (scales n) (T+argumentScale n ((q*r:ℕ):ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      exact low_bound_le q r hq (hs r hr).1 n hT hTq hL hκ (hcap r hr)
    _ = (q:ℝ)^(ε+κ)*T*(∑ r ∈ s, coefficient q r (scales n) (T+argumentScale n ((q*r:ℕ):ℝ))) := by rw [Finset.mul_sum]
    _ ≤ (q:ℝ)^(ε+κ)*T*(1188*T^10*D^4*(q.divisors.card:ℝ)^2) := by gcongr
    _ = _ := by ring

theorem large_bound_le (q r : ℕ) (hq : 0 < q) (hr : 0 < r) (n : DyadicSeries.Scale)
    {T A ε : ℝ} (hT : 1 ≤ T) (hA : 0 ≤ A) (hX : 1 ≤ argumentScale n ((q*r:ℕ):ℝ)) :
    SupportedZeroFourier.largeBound q r T ((q*r:ℕ):ℝ) n A ε / ((q*r:ℕ):ℝ) ≤
      (q:ℝ)^ε*T^3*coefficient q r (scales n) (1+argumentScale n ((q*r:ℕ):ℝ)*T) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hc : (0:ℝ) < ((q*r:ℕ):ℝ) := by positivity
  have hT0 : 0 < T := by positivity
  have hdec : (1+argumentScale n ((q*r:ℕ):ℝ)/T)^(-A) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)
  have hb : 0 ≤ SupportedZeroFrequencyDecay.bound q r
      (ZeroMinusSeries.decayScale n T ((q*r:ℕ):ℝ) 0)
      (ZeroMinusSeries.decayScale n T ((q*r:ℕ):ℝ) 1)
      (ZeroMinusSeries.decayScale n T ((q*r:ℕ):ℝ) 2) := by
    unfold SupportedZeroFrequencyDecay.bound SupportedZeroFrequencyDecay.nonzeroMass ZeroFrequencyDecay.mass
    have h0 := ZeroMinusSeries.decayScale_pos n hT hc hX 0
    have h1 := ZeroMinusSeries.decayScale_pos n hT hc hX 1
    have h2 := ZeroMinusSeries.decayScale_pos n hT hc hX 2
    split_ifs <;> positivity
  unfold SupportedZeroFourier.largeBound
  calc
    _ ≤ ((q:ℝ)^(ε-2)/((q*r:ℕ):ℝ))*Real.sqrt (volumeScale n)*T^3*
        (argumentScale n ((q*r:ℕ):ℝ))*
        SupportedZeroFrequencyDecay.bound q r
          (ZeroMinusSeries.decayScale n T ((q*r:ℕ):ℝ) 0)
          (ZeroMinusSeries.decayScale n T ((q*r:ℕ):ℝ) 1)
          (ZeroMinusSeries.decayScale n T ((q*r:ℕ):ℝ) 2) / ((q*r:ℕ):ℝ) := by
      gcongr
      exact hdec.trans hX
    _ = _ := by
      rw [Real.rpow_sub hq0]
      norm_num only [Real.rpow_ofNat]
      unfold coefficient ZeroMinusSeries.decayScale argumentScale
      simp only [Nat.cast_mul]
      have hv := Real.sq_sqrt (volumeScale_pos n).le
      unfold volumeScale at hv ⊢
      field_simp
      rw [hv]

theorem sum_large_bound (q : ℕ) (hq : 0 < q) (s : Finset ℕ) (n : DyadicSeries.Scale)
    {T C D A ε : ℝ} (hT : 1 ≤ T) (hD : 1 ≤ D) (hA : 0 ≤ A)
    (hC : (q:ℝ)/2 ≤ C)
    (hpair : scales n 1*scales n 2 ≤ (q:ℝ)^2*T^2*D^2)
    (hX : argumentScale n C ≤ T^2*D)
    (hs : ∀ r ∈ s, 0 < r ∧ C/2 ≤ (q:ℝ)*r ∧ (q:ℝ)*r ≤ 2*C)
    (hlarge : ∀ r ∈ s, 1 ≤ argumentScale n ((q*r:ℕ):ℝ)) :
    (∑ r ∈ s, SupportedZeroFourier.largeBound q r T ((q*r:ℕ):ℝ) n A ε / ((q*r:ℕ):ℝ)) ≤
      1188*T^13*D^4*(q.divisors.card:ℝ)^2*(q:ℝ)^ε := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hR (r : ℕ) (hr : r ∈ s) : 0 ≤ 1+argumentScale n ((q*r:ℕ):ℝ)*T ∧
      1+argumentScale n ((q*r:ℕ):ℝ)*T ≤ 3*T^3*D := by
    have hc : (0:ℝ) < ((q*r:ℕ):ℝ) := by have := (hs r hr).1; positivity
    apply (height_bounds n hc hC0 _ hT hD hX).2
    simpa only [Nat.cast_mul] using (hs r hr).2.1
  have h := physical_sum_le s q hq (scales n) (scales_one_le n)
    (fun r => 1+argumentScale n ((q*r:ℕ):ℝ)*T) hC hT hD hpair hX hs hR
  calc
    _ ≤ ∑ r ∈ s, (q:ℝ)^ε*T^3*coefficient q r (scales n) (1+argumentScale n ((q*r:ℕ):ℝ)*T) := by
      apply Finset.sum_le_sum
      intro r hr
      exact large_bound_le q r hq (hs r hr).1 n hT hA (hlarge r hr)
    _ = (q:ℝ)^ε*T^3*(∑ r ∈ s, coefficient q r (scales n) (1+argumentScale n ((q*r:ℕ):ℝ)*T)) := by rw [Finset.mul_sum]
    _ ≤ (q:ℝ)^ε*T^3*(1188*T^10*D^4*(q.divisors.card:ℝ)^2) := by gcongr
    _ = _ := by ring

end DirichletWeylBound.SupportedZeroModulus
