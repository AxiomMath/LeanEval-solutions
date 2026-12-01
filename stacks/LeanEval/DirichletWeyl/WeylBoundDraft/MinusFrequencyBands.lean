module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusFrequencyBands
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllMinusFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Real Set
namespace DirichletWeylBound.MinusFrequencyBands
open HOctantPoisson StationaryRemainderRange

/-- A single genuine upper bound for both branch-specific minus Fourier scales. -/
def safeFrequency (T X : ℝ) : ℝ := T*(1+X)

lemma safeFrequency_pos {T X : ℝ} (hT : 1≤T) (hX : 0<X) : 0<safeFrequency T X := by
  unfold safeFrequency
  positivity

lemma frequency_le {T X : ℝ} (hT : 1≤T) (hX : 0<X) :
    AllMinusFourier.frequencyScale T X≤safeFrequency T X := by
  unfold AllMinusFourier.frequencyScale safeFrequency
  split_ifs <;> nlinarith

/-- Fixed delta1/4 has amplitude at most T³ on both branches, with no small-X singularity. -/
lemma amplitude_le {T X A : ℝ} (hT : 1≤T) (hX : 0<X) (hA : 0≤A) :
    AllMinusFourier.amplitude (1/4) A T X≤T^3 := by
  unfold AllMinusFourier.amplitude
  split_ifs with hx
  · norm_num only
    have hxpow := Real.rpow_le_one hX.le hx.le (by norm_num : (0 : ℝ)≤1/2)
    have ht := Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (3/2 : ℝ)≤3)
    calc
      _ ≤ 1*T^(3 : ℝ) := mul_le_mul hxpow ht (by positivity) (by norm_num)
      _ = _ := by norm_num
  · apply mul_le_of_le_one_right (by positivity)
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)

/-- Exact factor8 comparison between the dyadic center and every actual signed Fourier point. -/
lemma actual_frequency {q : ℕ} [NeZero q] {T κ : ℝ} (hT : 0≤T) (k : DyadicSeries.Scale)
    {M : Fin 3 → ℝ} {C : ℝ} (hM : ∀ i,0<M i) (hC : 0<C) {w : Index}
    (hw : w∈band q M C) (e : Signs) (i : Fin 3)
    (hi : 8*(safeFrequency T (NormalizedMinusEstimate.argumentScale k C))*(q : ℝ)^κ≤M i*DyadicPoisson.scales k i/C) :
    (safeFrequency T (NormalizedMinusEstimate.argumentScale k (modulus q w)))*(q : ℝ)^κ≤
      DyadicPoisson.scales k i*|(TriplePhaseFourier.frequency (modulus q w) (frequencies e w)) i| := by
  have hc := modulus_pos q w
  have hN := DyadicPoisson.scales_pos k i
  have hm := PlusFrequencyBands.band_frequency hw e i
  have hcu := (band_modulus hM hC hw).2
  have hX := (LargePhaseBands.argument_comparison k hM hC hw).2
  have hpow : 0≤(q : ℝ)^κ := Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hlow : M i*DyadicPoisson.scales k i/(4*C)≤DyadicPoisson.scales k i*|frequencies e w i|/modulus q w := by
    calc
      _ = DyadicPoisson.scales k i*(M i/2)/(2*C) := by ring
      _ ≤ DyadicPoisson.scales k i*|frequencies e w i|/modulus q w := by gcongr
  have hcenter : 2*(safeFrequency T (NormalizedMinusEstimate.argumentScale k C))*(q : ℝ)^κ≤M i*DyadicPoisson.scales k i/(4*C) := by
    have hh := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ)<4)).mpr hi
    refine le_of_eq_of_le ?_ (hh.trans_eq ?_)
    · ring
    · ring
  have ht : (safeFrequency T (NormalizedMinusEstimate.argumentScale k (modulus q w)))*(q : ℝ)^κ≤
      2*(safeFrequency T (NormalizedMinusEstimate.argumentScale k C))*(q : ℝ)^κ := by
    apply mul_le_mul_of_nonneg_right _ hpow
    dsimp [safeFrequency]
    nlinarith [mul_le_mul_of_nonneg_left hX hT]
  change _≤DyadicPoisson.scales k i*|frequencies e w i/modulus q w|
  rw [abs_div,abs_of_pos hc,← mul_div_assoc]
  exact ht.trans (hcenter.trans hlow)

/-- High-frequency predicate at the actual uniform safe center scale T*(1+X). -/
def high (q T κ : ℝ) (v : NonoscillatoryDyadicAssembly.Index) : Prop :=
  ∃ i : Fin 3, 8*safeFrequency T (NormalizedMinusEstimate.argumentScale (NonoscillatoryDyadicAssembly.primal v)
    (NonoscillatoryDyadicAssembly.modulus v))*q^κ≤
      NonoscillatoryDyadicAssembly.dual v i*DyadicPoisson.scales (NonoscillatoryDyadicAssembly.primal v) i/
        NonoscillatoryDyadicAssembly.modulus v

lemma actual_norm {q : ℕ} [NeZero q] {T κ : ℝ} (hT : 0≤T)
    (v : NonoscillatoryDyadicAssembly.Index) (hv : high q T κ v) (e : Signs) {w : Index}
    (hw : w∈band q (NonoscillatoryDyadicAssembly.dual v) (NonoscillatoryDyadicAssembly.modulus v)) :
    (safeFrequency T (NormalizedMinusEstimate.argumentScale (NonoscillatoryDyadicAssembly.primal v) (modulus q w)))*(q : ℝ)^κ≤
      ‖DyadicRescale.scale (NonoscillatoryDyadicAssembly.primal v)
        (TriplePhaseFourier.frequency (modulus q w) (frequencies e w))‖ := by
  obtain ⟨i,hi⟩ := hv
  apply (actual_frequency hT _ (fun _ => pow_pos (by norm_num) _) (pow_pos (by norm_num) _) hw e i hi).trans
  have hh := PiLp.norm_apply_le (DyadicRescale.scale (NonoscillatoryDyadicAssembly.primal v)
    (TriplePhaseFourier.frequency (modulus q w) (frequencies e w))) i
  simpa [DyadicRescale.scale_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (DyadicPoisson.scales_pos _ _)] using hh

end DirichletWeylBound.MinusFrequencyBands
